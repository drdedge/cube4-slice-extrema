"""Build exact degree-eight Lean tests and the associated cone partition."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from barrier import *
from itertools import count
from concurrent.futures import ThreadPoolExecutor
import os
import subprocess

HEADER="""namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
END="end Cube4Maximum.Subdivision"
def sparse(q):
    def key(e):
        return sum(16**i for i in e[0])
    return '['+','.join(f'(({",".join(str(u.count(i)) for i in range(5))}),{c})'
                      for u,c in sorted(q,key=key))+']'

def emit(dest):
    dest.mkdir(exist_ok=True,parents=True)
    trees=check()
    lines=[HEADER]
    leaves,branches=[],count()

    def split(v,i,j,p,q):
        if i>j:
            i,j,p,q=j,i,q,p
        raw=tuple(p*a+q*b for a,b in zip(v[i],v[j]))
        args=[points(v[:i]),points(v[i+1:j]),points(v[j+1:]),
              row(v[i]),row(v[j]),row(norm(raw)),str(p),str(q),str(m.gcd(*raw))]
        return ('splitI '+' '.join(args)+' (by decide +kernel) x hx',
                *children(v,i,j,p,q))

    def node(v,tree,s):
        ss=points([u+(0,) for u in s])
        if tree[0]!='edge':
            if tree[0]=='negative':
                k,q,r=0,[],[]
                (q,r)[tree[1]].append(([],1))
            else:
                k,q,r=tree
            n=len(leaves)
            args=f'{points(v)} {ss} {k} {sparse(q)} {sparse(r)}'
            leaves.append(f'theorem bleaf{n} : barrierTests {args} = true := by decide +kernel')
            return f'barrierTested _ _ _ _ _ bleaf{n}'
        _,i,j,p,q,l,r=tree
        call,left,right=split(v,i,j,p,q)
        a,b=node(left,l,s),node(right,r,s)
        name=f'bbranch{next(branches)}'
        lines.append(f'''theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ barH x) (hg : 0 ≤ barG x) :
    0 ≤ barP x (num ({ss}.map liftI) x x x x) := by
  rcases {call} with hl | hr
  · exact {a} x hl hn hh hg
  · exact {b} x hr hn hh hg''')
        return name

    goal='''(x 0+x 1-x 2-x 3 < x 4 ∧ x 4 < -x 0+x 1+x 2+x 3) ∨
      0 ≤ barP x (total (allSigns.map liftI) x) ∨ InCone (emptyRays.map liftI) x'''
    names=[node(v,t,s) if t else None for (v,s),t in zip(roots,trees,strict=True)]
    lines.append(f'def barCases (x : Point ℝ) := {goal}')
    for i,((v,_),name) in enumerate(zip(roots,names)):
        if name is None:continue
        lines.append(f'''theorem broot{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ barH x) (hg : 0 ≤ barG x) : barCases x := by
  refine Or.inr (Or.inl ?_)
  rw [wallRoot{i if i<12 else i-1} x hx hn]
  exact {name} x hx hn hh hg''')

    def partition(v):
        key=tuple(v)
        empty=False
        if key in walls:
            call,l,r=split(v,*walls[key])
            proof=f'''rcases {call} with hl | hr
  · exact {partition(l)} x hl hn hh hg
  · exact {partition(r)} x hr hn hh hg'''
        else:
            i=[vs for vs,_ in roots].index(v)
            if i==17:
                proof='exact Or.inr (Or.inr hx)'
                empty=True
            elif i==12:
                proof='''rcases exceptional_cases x hx with hi | h9 | h12
  · exact Or.inl hi
  · exact broot9 x h9 hn hh hg
  · exact broot13 x h12 hn hh hg'''
            else:return f'broot{i}'
        u='_' if empty else ''
        name=f'bregion{next(branches)}'
        lines.append(f'''theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    ({u}hn : x ≠ zero) ({u}hh : 0 ≤ barH x) ({u}hg : 0 ≤ barG x) : barCases x := by
  {proof}''')
        return name

    top=partition(V)
    lines.append(f'''theorem barrierPartition (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (hh : 0 ≤ barH x) (hg : 0 ≤ barG x) : {goal} :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn hh hg
#print axioms barrierPartition''')
    def write(name,imports,body):
        (dest/(name+'.lean')).write_bytes(('\n'.join(['import '+imp for imp in imports]+body+[END])+'\n').encode())
    batches=[]
    for i in range(0,len(leaves),5):
        name=f'BarrierBatch{i//5:02}'
        batches.append(name)
        write(name,['Check'],[HEADER]+leaves[i:i+5])
    write('BarrierPartition',['Split','Start','Walls']+batches,lines)
    return batches

if __name__=='__main__':
    out=Path(sys.argv[1]).resolve()
    batches=emit(out)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(out),env.get('LEAN_PATH','')])
    def test(name):
        subprocess.run(['lean','-DwarningAsError=true','-R',str(out),'-o',str(out/(name+'.olean')),str(out/(name+'.lean'))],env=env,check=True)
        print('PASS',name,flush=True)
    with ThreadPoolExecutor(max_workers=int(os.environ.get('BARRIER_JOBS','2'))) as pool:
        list(pool.map(test,batches))
    test('BarrierPartition')
