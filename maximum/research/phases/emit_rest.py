"""Build exact remaining minimum Lean tests and the associated cone partition."""

import math
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
from barrier import V, children, lin, norm, points, roots, row, walls
from emit_barrier import sparse
from minimum_rest import check, modes, weights

HEADER = """namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
END = "end Cube4Maximum.Subdivision"


def emit(dest):
    prefix, title = "rest", "Rest"
    trees = check()
    dest.mkdir(exist_ok=True, parents=True)
    lines = [HEADER]
    leaves, branches = [], count()

    def split(v, i, j, p, q):
        if i > j:
            i, j, p, q = j, i, q, p
        raw = tuple(p * a + q * b for a, b in zip(v[i], v[j]))
        args = [
            points(v[:i]),
            points(v[i + 1 : j]),
            points(v[j + 1 :]),
            row(v[i]),
            row(v[j]),
            row(norm(raw)),
            str(p),
            str(q),
            str(math.gcd(*raw)),
        ]
        return (
            "splitI " + " ".join(args) + " (by decide +kernel) x hx",
            *children(v, i, j, p, q),
        )

    def node(v, tree, s, lo=4096, hi=10000):
        ss = points([u + (0,) for u in s])
        if tree[0] == "edge":
            _, i, j, p, q, l, r = tree
            call, left, right = split(v, i, j, p, q)
            a, b = node(left, l, s, lo, hi), node(right, r, s, lo, hi)
            proof = f"""rcases {call} with hl | hr
  · exact {a} x hl hn hh hg
  · exact {b} x hr hn hh hg"""
        elif tree[0] == "offset":
            _, mid, l, r = tree
            a, b = node(v, l, s, lo, mid), node(v, r, s, mid, hi)
            proof = f"""rcases le_total (10000*(x 4*x 4)) ({mid}*barS x) with h|h
  · exact {a} x hx hn hh (by unfold restG; apply sub_nonneg.mpr; norm_num; exact h)
  · exact {b} x hx hn (by unfold restH; apply sub_nonneg.mpr; norm_num; exact h) hg"""
        else:
            if tree[0] == "negative":
                k, q, r = 0, [], []
                (q, r)[tree[1]].append(([], 1))
                rank, L = 4, []
            else:
                idx, k, q, r = tree
                rank, coeff = modes[idx]
                L = lin(
                    [sum(x * y for x, y in zip(ray, weights(rank, coeff))) for ray in v]
                ).items()
            n = len(leaves)
            args = f"{points(v)} {ss} {lo} {hi} {rank} {k} {sparse(q)} {sparse(r)} {sparse(L)}"
            leaves.append(
                f"theorem restleaf{n} : restTests {args} = true := by decide +kernel"
            )
            return f"restTested _ _ _ _ _ _ _ _ _ restleaf{n}"
        name = f"restbranch{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ restH x {lo}) (hg : 0 ≤ restG x {hi}) :
    restGoal x (num ({ss}.map liftI) x x x x) := by
  {proof}""")
        return name

    lines.append(f"def restAxis : List Ray := {points(roots[0][0])}")
    lines.append(f"def restEmpty : List Ray := {points(roots[17][0])}")
    goal = "restGoal x (total (allSigns.map liftI) x) ∨ InCone (restAxis.map liftI) x ∨ InCone (restEmpty.map liftI) x"
    for i, ((v, s), tree) in enumerate(zip(roots, trees, strict=True)):
        if tree is None:
            proof = "exact Or.inr (Or.inl hx)" if i == 0 else "exact Or.inr (Or.inr hx)"
        else:
            name = node(v, tree, s)
            proof = f"""apply Or.inl
  rw [wallTotal {points(v)} allSigns (by decide +kernel) (by decide +kernel) x hx hn]
  exact {name} x hx hn hh hg"""
        unused = "_" if tree is None else ""
        lines.append(f"""theorem restroot{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    ({unused}hn : x ≠ zero) ({unused}hh : 0 ≤ restH x 4096) ({unused}hg : 0 ≤ restG x 10000) : {goal} := by
  {proof}""")

    def partition(v):
        key = tuple(v)
        if key in walls:
            call, l, r = split(v, *walls[key])
            proof = f"""rcases {call} with hl | hr
  · exact {partition(l)} x hl hn hh hg
  · exact {partition(r)} x hr hn hh hg"""
        else:
            i = [vs for vs, _ in roots].index(v)
            return f"{prefix}root{i}"
        name = f"{prefix}region{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ restH x 4096) (hg : 0 ≤ restG x 10000) : {goal} := by
  {proof}""")
        return name

    top = partition(V)
    lines.append(f"""theorem {prefix}Partition (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (hh : 0 ≤ restH x 4096) (hg : 0 ≤ restG x 10000) : {goal} :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn hh hg
#print axioms {prefix}Partition""")

    def write(name, imports, body):
        (dest / (name + ".lean")).write_bytes(
            (
                "\n".join(["import " + imp for imp in imports] + body + [END]) + "\n"
            ).encode()
        )

    batches = []
    batch_size = 6
    for i in range(0, len(leaves), batch_size):
        name = f"{title}Batch{i // batch_size:02}"
        batches.append(name)
        write(name, [title + "Check"], [HEADER] + leaves[i : i + batch_size])
    top = title + "Partition"
    write(top, ["Split", "Start", "Walls"] + batches, lines)
    return batches, top


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(out), env.get("LEAN_PATH", "")])

    def test(name):
        subprocess.run(
            [
                "lean",
                "-DwarningAsError=true",
                "-R",
                str(out),
                "-o",
                str(out / (name + ".olean")),
                str(out / (name + ".lean")),
            ],
            env=env,
            check=True,
        )
        print("PASS", name, flush=True)

    with ThreadPoolExecutor(max_workers=int(os.environ.get("LOW_JOBS", "2"))) as pool:
        batches, top = emit(out)
        list(pool.map(test, batches))
        test(top)
