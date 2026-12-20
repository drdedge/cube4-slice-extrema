"""Generate and kernel-check the pair versus diagonal partition."""

import math
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "barrier"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from barrier import (
    E,
    V,
    children,
    diff,
    dot,
    lin,
    mul,
    norm,
    plus,
    points,
    roots,
    row,
    walls,
)
from emit_low import polynomial

HEADER = """namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 64000000
set_option maxRecDepth 8192
"""
END = "end Cube4Maximum.Subdivision"


def diag(v, signs):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    prod = mul(mul(a, b), mul(c, d))
    N = {}
    for sign in signs:
        f = lin([dot(x, sign) for x in v])
        N = plus(N, mul(f, mul(f, f)), 1, math.prod(sign))
    l = plus(plus(a, b), plus(c, d))
    L = mul(l, l)
    # 8*l*48*(l*S-l³/12 - t²*(l/2+2S/l)+t³)
    B = diff(mul(L, S), mul(L, L), 384, 32)
    B = plus(
        diff(B, mul(mul(t, t), plus(L, S, 1, 4)), 1, 192),
        mul(l, mul(t, mul(t, t))),
        1,
        384,
    )
    B = diff(B, mul(S, mul(diff(a, d), diff(a, d))), 100, 1)
    return diff(mul(prod, B), mul(mul(l, mul(S, S)), N), 1, 800)


def refine(v, signs, depth):
    """Return a leaf flag (0 pair, 1 outside, 2 diagonal) or the next weighted edge split."""
    h = [100 * x[0] + 42 * x[1] + 32 * x[2] + 27 * x[3] - 575 * x[4] for x in v]
    if max(h) <= 0:
        return 1
    poly = polynomial(v, signs, False)
    if min(diag(v, signs).values()) >= 0:
        return 2
    if min(poly.values()) >= 0:
        return 0
    if min(h) < 0:
        i, j = sorted((h.index(max(h)), h.index(min(h))))
        return i, j, abs(h[j]), abs(h[i])
    for m in ([2 * x[2] - x[1] for x in v], [3 * x[3] - x[1] for x in v]):
        if min(m) < 0 < max(m):
            i, j = sorted((m.index(min(m)), m.index(max(m))))
            return i, j, abs(m[j]), abs(m[i])
    if depth >= 24:
        raise ValueError(v, min(poly.items(), key=lambda item: item[1]))

    # Bisect the longest projected edge supporting a negative coefficient.
    if all(2 * x[2] >= x[1] and 3 * x[3] >= x[1] for x in v):
        poly = diag(v, signs)
    bad = min((key for key in poly if poly[key] < 0), key=lambda key: len(set(key)))
    w = [(a - b, c, d, t) for a, b, c, d, t in v]
    z = list(map(sum, w))
    pairs = [(i, j) for i, j in E if i in bad and j in bad and z[i] * z[j]]
    if not pairs:
        old = bad
        poly = diag(v, signs)
        bad = min((key for key in poly if poly[key] < 0), key=lambda key: len(set(key)))
        pairs = [
            (i, j) for i, j in E if i in old + bad and j in old + bad and z[i] * z[j]
        ]
    if not pairs:
        raise ValueError("unsupported", v[bad[0]])

    def distance(pair):
        i, j = pair
        return sum((a / z[i] - b / z[j]) ** 2 for a, b in zip(w[i], w[j]))

    i, j = max(pairs, key=distance)
    return i, j, z[j], z[i]


def emit(dest):
    dest.mkdir(exist_ok=True, parents=True)
    prefix, module = "early", "Walls"
    title = prefix.capitalize()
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

    def node(v, s, depth=0):
        tree = refine(v, s, depth)
        ss = points([u + (0,) for u in s])
        if isinstance(tree, int):
            n = len(leaves)
            args = f"{points(v)} {ss} {str(tree).lower()}"
            leaves.append(
                f"theorem {prefix}leaf{n} : {prefix}Tests {args} = true := by decide +kernel"
            )
            return f"{prefix}Tested _ _ _ {prefix}leaf{n}"
        call, left, right = split(v, *tree)
        a, b = node(left, s, depth + 1), node(right, s, depth + 1)
        raw = f"num ({ss}.map liftI) x x x x"
        name = f"{prefix}branch{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hh : 575*x 4 < 100*x 0+42*x 1+32*x 2+27*x 3) :
    0 ≤ lowP x ({raw}) ∨ 0 ≤ earlyP x ({raw}) := by
  rcases {call} with hl | hr
  · exact {a} x hl hh
  · exact {b} x hr hh""")
        return name

    goal = "0 ≤ lowP x (total (allSigns.map liftI) x) ∨ 0 ≤ earlyP x (total (allSigns.map liftI) x)"
    names = [node(v, s) for v, s in roots]
    print(len(leaves), "leaves", flush=True)
    for i, ((v, _), name) in enumerate(zip(roots, names)):
        lines.append(f"""theorem {prefix}root{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 575*x 4 < 100*x 0+42*x 1+32*x 2+27*x 3) : {goal} := by
  rw [wallTotal {points(v)} allSigns (by decide +kernel) (by decide +kernel) x hx hn]
  exact {name} x hx hh""")

    def partition(v):
        key = tuple(v)
        if key in walls:
            call, l, r = split(v, *walls[key])
            proof = f"""rcases {call} with hl | hr
  · exact {partition(l)} x hl hn hh
  · exact {partition(r)} x hr hn hh"""
        else:
            i = [vs for vs, _ in roots].index(v)
            return f"{prefix}root{i}"
        name = f"{prefix}region{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 575*x 4 < 100*x 0+42*x 1+32*x 2+27*x 3) : {goal} := by
  {proof}""")
        return name

    top = partition(V)
    lines.append(f"""theorem {prefix}Partition (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (hh : 575*x 4 < 100*x 0+42*x 1+32*x 2+27*x 3) : {goal} :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn hh
#print axioms {prefix}Partition""")

    def write(name, imports, body):
        (dest / (name + ".lean")).write_bytes(
            (
                "\n".join(["import " + imp for imp in imports] + body + [END]) + "\n"
            ).encode()
        )

    batches = []
    for i in range(0, len(leaves), 10):
        name = f"{title}Batch{i // 10:02}"
        batches.append(name)
        write(name, [title + "Check"], [HEADER] + leaves[i : i + 10])
    top = title + "Partition"
    write(top, ["Split", "Start", module] + batches, lines)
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
