"""Emit minPartition from exact integer coefficients. No optimiser is used."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from mincones import *
from itertools import count

def emit(dest):
    dest.mkdir(exist_ok=True,parents=True)
    trees=json.loads(Path(__file__).with_name('mincover.json').read_text())
    header="""namespace Cube4Maximum.Subdivision
open Lean.Grind
set_option maxHeartbeats 8000000
"""
    lines = [header, """variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
"""]
    leaves, branches = [], count()
    def split(v, i, j, p, q):
        if i > j:
            i, j, p, q = j, i, q, p
        z = [p*a+q*b for a,b in zip(v[i],v[j])]
        g = m.gcd(*z)
        w = tuple(a//g for a in z)
        args = [points(v[:i]), points(v[i+1:j]), points(v[j+1:]),
                row(v[i]), row(v[j]), row(w), str(p), str(q), str(g)]
        return ('splitI '+' '.join(args)+' (by decide +kernel) x hx',
                v[:i]+[w]+v[i+1:], v[:j]+[w]+v[j+1:])


    def node(v, tree, s):
        ss = points([u+(0,) for u in s])
        if len(tree) != 4:
            k,*q = tree
            assert len(q)==25 and k>=0
            P,H,_ = forms(v,s)
            xs = list(map(lin,zip(*v)))
            Q = {}
            for coeff,(f,g) in zip(q,it.product(xs,repeat=2)):
                Q=diff(Q,mul(f,g),1,-coeff)
            for h in H:
                z=diff(P,mul(h,Q),k,-1)
                assert all(z.get(j,0)>=(0 if k else 1) for j in C(range(5),4))
            n = len(leaves)
            leaves.append(f'theorem mleaf{n} : minTests {points(v)} {ss} {k} {matrix(q)} = true := by decide +kernel')
            return f'minTested _ _ _ _ mleaf{n}'
        i,j,l,r = tree
        call,left,right = split(v,i,j,v[j][0],v[i][0])
        a,b = node(left,l,s), node(right,r,s)
        name = f'mbranch{next(branches)}'
        lines.append(f'''theorem {name} (x : Point R) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (he : minFeasible x) :
    48*41421357*x 0*x 1*x 2*x 3 ≤ 100000000*num ({ss}.map liftI) x x x x := by
  rcases {call} with hl | hr
  · exact {a} x hl hn he
  · exact {b} x hr hn he''')
        return name


    goal='''total (allSigns.map liftI) x = num ((allSigns.take 8).map liftI) x x x x ∨
      total (allSigns.map liftI) x = num ((allSigns.take 4).map liftI) x x x x ∨
      48*41421357*x 0*x 1*x 2*x 3 ≤ 100000000*total (allSigns.map liftI) x ∨
      InCone (emptyRays.map liftI) x'''
    names = [node(v,t,s) if t else None for (v,s),t in zip(roots,trees,strict=True)]
    lines.append('variable [DecidableLE R]')
    lines.append(f'def minCases (x : Point R) := {goal}')

    def partition(v):
        key = tuple(v)
        if key in walls:
            call,l,r = split(v,*walls[key])
            proof = f'''rcases {call} with hl | hr
  · exact {partition(l)} x hl hn he
  · exact {partition(r)} x hr hn he'''
        else:
            i = [vs for vs,_ in roots].index(v)
            if i==17:
                lines.append('omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in')
                proof='exact Or.inr (Or.inr (Or.inr hx))'
            else:
                ss = points([u+(0,) for u in roots[i][1]])
                proof = f'''have eq : total (allSigns.map liftI) x = num ({ss}.map liftI) x x x x :=
    wallTotal {points(v)} allSigns (by decide +kernel) (by decide +kernel) x hx hn
  '''
                if i==0:
                    proof+='exact Or.inl eq'
                elif i==11:
                    proof+='exact Or.inr (Or.inl eq)'
                else:
                    proof+=f'''refine Or.inr (Or.inr (Or.inl ?_))
  rw [eq]
  exact {names[i]} x hx hn he'''
        hn = "hn" if " hn" in proof else "_hn"
        he = "he" if " he" in proof else "_he"
        name = f'mregion{next(branches)}'
        lines.append(f'''theorem {name} (x : Point R) (hx : InCone ({points(v)}.map liftI) x)
    ({hn} : x ≠ zero) ({he} : minFeasible x) : minCases x := by
  {proof}''')
        return name

    top = partition(V)
    lines.append(f'''theorem minPartition (x : Point R) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (he : minFeasible x) : {goal} :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn he
#print axioms minPartition
end Cube4Maximum.Subdivision''')
    imports=['import Split','import Start','import Walls']
    for i in range(0,len(leaves),8):
        name=f'MinBatch{i//8:02}'
        imports.append('import '+name)
        (dest/(name+'.lean')).write_bytes(('\n'.join(['import GeneralMin',header]+leaves[i:i+8]+['end Cube4Maximum.Subdivision'])+'\n').encode())
    (dest/'MinPartition.lean').write_bytes(('\n'.join(imports+lines)+'\n').encode())
    assert len(leaves)==67
    print(len(leaves),'verified integer leaves')

if __name__=='__main__':
    from concurrent.futures import ThreadPoolExecutor
    import subprocess,os
    out=Path(sys.argv[1]).resolve()
    emit(out)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(out),env.get('LEAN_PATH','')])
    def check(name):
        subprocess.run(['lean','-DwarningAsError=true','-R',str(out),'-o',str(out/(name+'.olean')),str(out/(name+'.lean'))],env=env,check=True)
        print('PASS',name,flush=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(check, ['MinBatch%02d'%i for i in range(9)]))
    check('MinPartition')
