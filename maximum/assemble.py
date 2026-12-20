"""Emit proof terms. Every split, leaf and wall is checked again by Lean."""
def assemble(dest, roots, trees, walls, start, points, row):
    lines = [*(f'import Batch{i:02}' for i in range(41)), '''import Split
import Walls
import Start
namespace Cube4Maximum.Subdivision
open Lean.Grind
set_option maxHeartbeats 4000000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
def compactBound (x : Point R) [DecidableLE R] :=
  10000000 * total (allSigns.map liftI) x ≤ 48*27*120778*x 0*x 1*x 2*x 3
def inside14 (x : Point R) :=
  x 0+x 1-x 2-x 3 < x 4 ∧ x 4 < -x 0+x 1+x 2+x 3
''']
    import math
    from itertools import count
    leaves, branches = count(), count()

    def split(v, i, j, p, q):
        if i > j:
            i, j, p, q = j, i, q, p
        z = [p*a+q*b for a,b in zip(v[i],v[j])]
        g = math.gcd(*z)
        w = tuple(a//g for a in z)
        args = [points(v[:i]), points(v[i+1:j]), points(v[j+1:]),
                row(v[i]), row(v[j]), row(w), str(p), str(q), str(g)]
        return ('splitI '+' '.join(args)+' (by decide +kernel) x hx',
                v[:i]+[w]+v[i+1:], v[:j]+[w]+v[j+1:])

    def node(v, tree, ss):
        if len(tree) != 4:
            return f'tested _ _ _ _ terminal{next(leaves):03}'
        i,j,l,r = tree
        call,left,right = split(v,i,j,v[j][0],v[i][0])
        a,b = node(left,l,ss), node(right,r,ss)
        name = f'branch{next(branches)}'
        lines.append(f'''theorem {name} (x : Point R) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (he : H x x = 0) :
    10000000*num ({ss}.map liftI) x x x x ≤ 48*27*120778*x 0*x 1*x 2*x 3 := by
  rcases {call} with hl | hr
  · exact {a} x hl hn he
  · exact {b} x hr hn he''')
        return name

    names = [node(v,t,points([u+(0,) for u in s])) for (v,s),t in zip(roots,trees)]
    assert next(leaves) == 406
    lines.append('variable [DecidableLE R]')
    for i,((v,_),name) in enumerate(zip(roots,names)):
        lines.append(f'''theorem rootBound{i} (x : Point R) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (he : H x x = 0) : compactBound x := by
  unfold compactBound
  rw [wallRoot{i} x hx hn]
  exact {name} x hx hn he''')

    def partition(v):
        key = tuple(v)
        if key in walls:
            call,l,r = split(v,*walls[key])
            proof = f'''rcases {call} with hl | hr
  · exact {partition(l)} x hl hn he
  · exact {partition(r)} x hr hn he'''
        elif v in [vs for vs,_ in roots]:
            i = [vs for vs,_ in roots].index(v)
            proof = f'exact Or.inr (rootBound{i} x hx hn he)'
        elif v[-1] == start[-1]:
            proof = 'exact False.elim (empty_impossible x hx hn he)'
        else:
            proof = '''rcases exceptional_cases x hx with hi | h9 | h12
  · exact Or.inl hi
  · exact Or.inr (rootBound9 x h9 hn he)
  · exact Or.inr (rootBound12 x h12 hn he)'''
        name = f'region{next(branches)}'
        lines.append(f'''theorem {name} (x : Point R) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (he : H x x = 0) : inside14 x ∨ compactBound x := by
  {proof}''')
        return name

    top = partition(start)
    lines.append(f'''theorem sorted_partition (x : Point R) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (he : H x x = 0) : inside14 x ∨ compactBound x :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn he
#print axioms sorted_partition
end Cube4Maximum.Subdivision''')
    (dest/'Partition.lean').write_bytes(('\n'.join(lines)+'\n').encode())
