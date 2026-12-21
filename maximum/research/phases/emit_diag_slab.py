"""Build exact diagonal slab maximum Lean tests and the associated cone partition."""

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
from diag_slab import HIGH, LOW, WEIGHTS, check
from emit_barrier import sparse

HEADER = """namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
END = "end Cube4Maximum.Subdivision"


def tail_checker(dest):
    """Specialise the same Lean checker with the second chord and fresh names."""
    src = (here / "DiagSlabCheck.lean").read_text(encoding="utf-8")

    def coefficients(interval):
        lo, hi, a, b = interval
        return (lo**2, hi**2, a, b)

    # Reverse so 2916 becomes 6724 before 529 becomes 2916.
    for old, new in reversed(list(zip(coefficients(LOW), coefficients(HIGH)))):
        assert src.count(str(old)) == 2
        src = src.replace(str(old), str(new))
    src = src.replace("DiagSlab", "DiagTail").replace("diagSlab", "diagTail")
    (dest / "DiagTailCheck.lean").write_bytes(src.encode())


def emit(dest, *, tail=False, band=None):
    prefix, title = ("diagTail", "DiagTail") if tail else ("diagSlab", "DiagSlab")
    goal_name = prefix + "Goal"
    dest.mkdir(exist_ok=True, parents=True)
    if band is None:
        trees = check(tail=tail)
        h, g = prefix + "H", prefix + "G"
        checker, module = prefix, title
    else:
        import envelope

        trees = envelope.check(band)
        prefix, title = "env" + envelope.BANDS[band], "Env" + envelope.BANDS[band]
        goal_name = f"envGoal {band}"
        h, g = f"envH {band}", f"envG {band}"
        checker, module = "env", "Envelope"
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
                k, q, r, mode = 0, [], [], -1
                (q, r)[tree[1]].append(([], 1))
            else:
                k, q, r, mode = tree[:4]
                if len(tree) == 5:
                    squares = tree[4]
            weight = row(WEIGHTS[mode] + (0,) if mode >= 0 else (0,) * 5)
            n = len(leaves)
            args = f"{points(v)} {ss} "
            if band is not None:
                kind = {-1: 0, -2: 1}.get(mode, 2)
                args += f"{band} {kind} "
            args += f"{k} {sparse(q)} {sparse(r)} {weight}"
            if band is not None:
                args += (
                    " ["
                    + ",".join(f"({sparse(w)},{sparse(p)})" for w, p in squares)
                    + "]"
                )
            holes = "_ " * (6 if band is None else 9)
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
    {goal_name} x (slabRaw ({ss}.map liftI) x) := by
  rcases {call} with hl | hr
  · exact {a} x hl hn hh hg
  · exact {b} x hr hn hh hg""")
        return name

    goal = f"{goal_name} x (slabNum (allSigns.map liftI) x)"
    intro = "apply Or.inl\n  " if band else ""
    if band:
        goal += f" ∨ InCone ({points(roots[11][0])}.map liftI) x"
    for i, ((v, s), tree) in enumerate(zip(roots, trees, strict=True)):
        if tree is None:
            assert i == 11 and band
            lines.append(f"""theorem {prefix}root11 (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (_hn : x ≠ zero) (_hh : 0 ≤ {h} x) (_hg : 0 ≤ {g} x) : {goal} := .inr hx""")
            continue
        name = node(v, tree, s)
        lines.append(f"""theorem {prefix}root{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ {h} x) (hg : 0 ≤ {g} x) : {goal} := by
  {intro}rw [slabWallTotal {points(v)} allSigns (by decide +kernel) (by decide +kernel) x hx hn]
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
    batch_size = 8 if band == 2 else 5
    for i in range(0, len(leaves), batch_size):
        name = f"{title}Batch{i // batch_size:02}"
        batches.append(name)
        write(name, [module + "Check"], [HEADER] + leaves[i : i + batch_size])
    top = title + "Partition"
    write(top, ["Split", "Start", "SlabWalls"] + batches, lines)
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
        if "--tail" in sys.argv:
            tail_checker(out)
            test("DiagTailCheck")
        for band in range(3) if "--envelope" in sys.argv else [None]:
            batches, top = emit(out, tail="--tail" in sys.argv, band=band)
            list(pool.map(test, batches))
            test(top)
