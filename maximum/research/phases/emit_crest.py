"""Build exact deep section maximum Lean tests and the associated cone partition."""

import math
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
from barrier import V, children, lin, mul, norm, points, roots, row, walls
from crest_cert import check
from emit_barrier import sparse

HEADER = """namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
END = "end Cube4Maximum.Subdivision"


def emit(dest, range_mode=False, high=None):
    prefix, title, goal_name = "crest", "Crest", "crestGoal"
    if range_mode:
        from range_cert import TRIPLE
        from range_cert import check as replay

        prefix, title, goal_name = "range", "Range", "rangeGoal"
    else:
        replay = check
    dest.mkdir(exist_ok=True, parents=True)
    if high is None:
        trees = replay()
        checker, module, band = prefix, title, ""
        h, g = prefix + "H", prefix + "G"
    else:
        from range_cert import PAIR, handoff

        trees = handoff(high)
        checker, module, goal_name = "handoff", "Handoff", "handoffGoal"
        title = "HandoffHigh" if high else "HandoffLow"
        prefix = title[0].lower() + title[1:]
        band = "true" if high else "false"
        h, g = "handoffH " + band, "handoffG " + band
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

    def node(v, tree, s):
        ss = points([u + (0,) for u in s])
        if tree[0] != "edge":
            l, j, tri = [], 1, False
            if tree[0] == "negative":
                k, q, r = 0, [], []
                (q, r)[tree[1]].append(([], 1))
            else:
                k, q, r, mode = tree[:4]
                tri = range_mode and tree[4]
                coeffs, j = (
                    TRIPLE[mode]
                    if tri
                    else PAIR[mode]
                    if band
                    else [
                        ((1, 1, 1, 1), 1),
                        ((11, 11, 11, 6), 10),
                        ((7, 7, 0, 0), 5),
                        ((15, 15, 11, 0), 12),
                    ][mode]
                )
                l = lin([sum(x * y for x, y in zip(ray, coeffs)) for ray in v]).items()

                # N in Lean contains an extra T, so restore it in both multipliers.
                t = lin([ray[4] for ray in v])

                def restore(poly):
                    return mul({tuple(k): a for k, a in poly}, t).items()

                q, r = restore(q), restore(r)
            n = len(leaves)
            extra = band + " " if band else ""
            args = f"{points(v)} {ss} {extra}{k} {sparse(q)} {sparse(r)}"
            args += f" {sparse(l)} {j}"
            if range_mode:
                args += " true" if tri else " false"
            holes = "_ " * (9 if band else 8 if range_mode else 7)
            leaves.append(
                f"theorem {prefix}leaf{n} : {checker}Tests {args} = true := by decide +kernel"
            )
            return f"{checker}Tested {holes}{prefix}leaf{n}"
        _, i, j, p, q, l, r = tree
        call, left, right = split(v, i, j, p, q)
        a, b = node(left, l, s), node(right, r, s)
        name = f"{prefix}branch{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ {h} x) (hg : 0 ≤ {g} x) :
    {goal_name} x (num ({ss}.map liftI) x x x x) := by
  rcases {call} with hl | hr
  · exact {a} x hl hn hh hg
  · exact {b} x hr hn hh hg""")
        return name

    lines.append(f"def {prefix}Empty : List Ray := {points(roots[17][0])}")
    goal = f"{goal_name} x (total (allSigns.map liftI) x) ∨ InCone ({prefix}Empty.map liftI) x"
    for i, ((v, s), tree) in enumerate(zip(roots, trees, strict=True)):
        if i == 17:
            lines.append(f"""theorem {prefix}root17 (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (_hn : x ≠ zero) (_hh : 0 ≤ {h} x) (_hg : 0 ≤ {g} x) : {goal} := Or.inr hx""")
            continue
        name = node(v, tree, s)
        lines.append(f"""theorem {prefix}root{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ {h} x) (hg : 0 ≤ {g} x) : {goal} := by
  apply Or.inl
  rw [wallTotal {points(v)} allSigns (by decide +kernel) (by decide +kernel) x hx hn]
  exact {name} x hx hn hh hg""")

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
    (hn : x ≠ zero) (hh : 0 ≤ {h} x) (hg : 0 ≤ {g} x) : {goal} := by
  {proof}""")
        return name

    top = partition(V)
    lines.append(f"""theorem {prefix}Partition (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (hh : 0 ≤ {h} x) (hg : 0 ≤ {g} x) : {goal} :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn hh hg
#print axioms {prefix}Partition""")

    def write(name, imports, body):
        (dest / (name + ".lean")).write_bytes(
            (
                "\n".join(["import " + imp for imp in imports] + body + [END]) + "\n"
            ).encode()
        )

    batches = []
    batch_size = 5
    for i in range(0, len(leaves), batch_size):
        name = f"{title}Batch{i // batch_size:02}"
        batches.append(name)
        write(name, [module + "Check"], [HEADER] + leaves[i : i + batch_size])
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
        handoff_mode = "--handoff" in sys.argv[2:]
        for high in [False, True] if handoff_mode else [None]:
            batches, top = emit(out, handoff_mode or "--range" in sys.argv[2:], high)
            list(pool.map(test, batches))
            test(top)
