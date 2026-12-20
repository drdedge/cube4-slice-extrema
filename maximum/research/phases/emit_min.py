"""Build exact slab minimum Lean tests and the associated cone partition."""

import math
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
from barrier import V, children, norm, points, roots, row, walls
from emit_barrier import sparse
from slab_min_cert import check

HEADER = """namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
END = "end Cube4Maximum.Subdivision"


def emit(dest, *, high=False):
    if high:
        from high_cert import check as replay

        prefix, stem, module = "high", "high", "High"
    else:
        prefix, stem, module = "slabMin", "min", "SlabMin"
        replay = check
    dest.mkdir(exist_ok=True, parents=True)
    trees = replay()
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
            squares = []
            if tree[0] == "negative":
                k, q, r = 0, [], []
                (q, r)[tree[1]].append(([], 1))
            elif high and len(tree) == 4:
                k, q, r, squares = tree
            else:
                k, q, r = tree
            n = len(leaves)
            args = f"{points(v)} {ss} {k} {sparse(q)} {sparse(r)}"
            params = "_ _ _ _ _"
            if high:
                terms = [f"({sparse(w)},{sparse(p)})" for w, p in squares]
                args += " [" + ",".join(terms) + "]"
                params += " _"
            leaves.append(
                f"theorem {stem}leaf{n} : {prefix}Tests {args} = true := by decide +kernel"
            )
            return f"{prefix}Tested {params} {stem}leaf{n}"
        _, i, j, p, q, l, r = tree
        call, left, right = split(v, i, j, p, q)
        a, b = node(left, l, s), node(right, r, s)
        name = f"{stem}branch{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ {prefix}H x) (hg : 0 ≤ {prefix}G x) :
    0 ≤ {prefix}P x (slabRaw ({ss}.map liftI) x) := by
  rcases {call} with hl | hr
  · exact {a} x hl hn hh hg
  · exact {b} x hr hn hh hg""")
        return name

    exceptions = [(11, "Pair"), (17, "Empty")]
    if not high:
        exceptions.insert(0, (0, "Axis"))
    cones = []
    for index, label in exceptions:
        lines.append(f"def {prefix}{label} : List Ray := {points(roots[index][0])}")
        cones.append(f"InCone ({prefix}{label}.map liftI) x")
    goal = f"0 ≤ {prefix}P x (slabNum (allSigns.map liftI) x) ∨\n      " + " ∨ ".join(
        cones
    )
    names = [
        node(v, t, s) if t else None for (v, s), t in zip(roots, trees, strict=True)
    ]
    special = {11: "Or.inr (Or.inl hx)", 17: "Or.inr (Or.inr hx)"}
    if not high:
        special = {i: f"Or.inr ({proof})" for i, proof in special.items()}
        special[0] = "Or.inr (Or.inl hx)"
    for i, ((v, _), name) in enumerate(zip(roots, names)):
        if name is None:
            lines.append(f"""theorem {stem}root{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (_hn : x ≠ zero) (_hh : 0 ≤ {prefix}H x) (_hg : 0 ≤ {prefix}G x) : {goal} :=
  {special[i]}""")
            continue
        lines.append(f"""theorem {stem}root{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ {prefix}H x) (hg : 0 ≤ {prefix}G x) : {goal} := by
  apply Or.inl
  rw [slabWallTotal {points(v)} allSigns (by decide +kernel) (by decide +kernel) x hx hn]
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
            return f"{stem}root{i}"
        name = f"{stem}region{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ {prefix}H x) (hg : 0 ≤ {prefix}G x) : {goal} := by
  {proof}""")
        return name

    top = partition(V)
    lines.append(f"""theorem {prefix}Partition (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (hh : 0 ≤ {prefix}H x) (hg : 0 ≤ {prefix}G x) : {goal} :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn hh hg
#print axioms {prefix}Partition""")

    def write(name, imports, body):
        (dest / (name + ".lean")).write_bytes(
            (
                "\n".join(["import " + imp for imp in imports] + body + [END]) + "\n"
            ).encode()
        )

    batches = []
    for i in range(0, len(leaves), 10):
        name = f"{module}Batch{i // 10:02}"
        batches.append(name)
        write(name, [module + "Check"], [HEADER] + leaves[i : i + 10])
    top = module + "Partition"
    write(top, ["Split", "Start", "SlabWalls"] + batches, lines)
    return batches, top


def run(*, high=False):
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
        batches, top = emit(out, high=high)
        list(pool.map(test, batches))
        test(top)


if __name__ == "__main__":
    run()
