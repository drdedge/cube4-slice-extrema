"""Generate and kernel-check the low-offset section and slab partitions."""

import math
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "barrier"))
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

HEADER = """namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
END = "end Cube4Maximum.Subdivision"


def polynomial(v, signs, slab, *, wider=False):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    prod = mul(mul(a, b), mul(c, d))
    s = plus(a, b)
    N = {}
    for sign in signs:
        f = lin([dot(x, sign) for x in v])
        square = mul(f, f)
        power = mul(square, square) if slab else mul(f, square)
        N = plus(N, power, 1, math.prod(sign))
    if slab:
        G = diff(prod, N, 192, 1)
        if wider:
            # Complementary cone. Bound 10000 S g by 1104 S + 39840 t².
            B = plus(S, mul(t, t), 1104, 39840)
            return diff(mul(prod, B), mul(S, G), 192, 10000)
        B = plus(diff(mul(s, s), mul(s, t), 20, 17), S, 1, 28)
        return diff(
            mul(mul(prod, t), diff(B, mul(c, c), 192, 1)), mul(mul(s, S), G), 1, 34
        )

    # The section checker restores the common factor T, including on T = 0.
    u = plus(s, plus(c, d), 5, 2)
    t5 = lin([5 * x[4] for x in v])
    w = plus(u, t5)
    B = diff(plus(mul(w, w), S, 1, 50), mul(t5, t5), 1, 2)
    P = diff(mul(u, prod), mul(B, N), 960, 1)
    return diff(mul(P, u), mul(mul(c, c), prod), 1, 10)


def refine(v, signs, slab, cutoff, depth, *, wider=False):
    """Return a Boolean leaf flag or the next weighted edge split."""
    h = [x[0] + x[1] - cutoff * x[4] for x in v]
    if wider:
        h = [-a for a in h]
    if max(h) <= 0:
        return True
    poly = polynomial(v, signs, slab, wider=wider)
    if min(poly.values()) >= 0:
        return False
    if min(h) < 0:
        i, j = sorted((h.index(max(h)), h.index(min(h))))
        return i, j, abs(h[j]), abs(h[i])
    if depth >= (32 if wider else 24):
        raise ValueError(v, min(poly.items(), key=lambda item: item[1]))

    if wider:
        # Bisect the longest edge in the simplex sum(x) = 1.
        z = list(map(sum, v))
        i, j = max(
            E,
            key=lambda ij: sum(
                (a / z[ij[0]] - b / z[ij[1]]) ** 2 for a, b in zip(v[ij[0]], v[ij[1]])
            ),
        )
        return i, j, z[j], z[i]

    # Bisect the longest projected edge supporting a negative coefficient.
    bad = min((key for key in poly if poly[key] < 0), key=lambda key: len(set(key)))
    w = [(a - b, c, d, t) for a, b, c, d, t in v]
    z = list(map(sum, w))
    pairs = [(i, j) for i, j in E if i in bad and j in bad and z[i] * z[j]]
    if not pairs:
        raise ValueError("unsupported", bad)

    def distance(pair):
        i, j = pair
        return sum((a / z[i] - b / z[j]) ** 2 for a, b in zip(w[i], w[j]))

    i, j = max(pairs, key=distance)
    return i, j, z[j], z[i]


def emit(dest, slab, *, wider=False):
    dest.mkdir(exist_ok=True, parents=True)
    if slab:
        prefix = "wider" if wider else "slab"
        cutoff, total, wall, module = 7, "slabNum", "slabWallTotal", "SlabWalls"
    else:
        prefix, cutoff, total, wall, module = "low", 9, "total", "wallTotal", "Walls"
    hypothesis = "x 0+x 1 < 7*x 4" if wider else f"{cutoff}*x 4 < x 0+x 1"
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
        tree = refine(v, s, slab, cutoff, depth, wider=wider)
        ss = points([u + (0,) for u in s])
        if isinstance(tree, bool):
            n = len(leaves)
            args = f"{points(v)} {ss} {str(tree).lower()}"
            leaves.append(
                f"theorem {prefix}leaf{n} : {prefix}Tests {args} = true := by decide +kernel"
            )
            return f"{prefix}Tested _ _ _ {prefix}leaf{n}"
        call, left, right = split(v, *tree)
        a, b = node(left, s, depth + 1), node(right, s, depth + 1)
        raw = f"slabRaw ({ss}.map liftI) x" if slab else f"num ({ss}.map liftI) x x x x"
        name = f"{prefix}branch{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hh : {hypothesis}) :
    0 ≤ {prefix}P x ({raw}) := by
  rcases {call} with hl | hr
  · exact {a} x hl hh
  · exact {b} x hr hh""")
        return name

    goal = f"0 ≤ {prefix}P x ({total} (allSigns.map liftI) x)"
    names = [node(v, s) for v, s in roots]
    print(len(leaves), "leaves", flush=True)
    for i, ((v, _), name) in enumerate(zip(roots, names)):
        lines.append(f"""theorem {prefix}root{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : {hypothesis}) : {goal} := by
  rw [{wall} {points(v)} allSigns (by decide +kernel) (by decide +kernel) x hx hn]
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
    (hn : x ≠ zero) (hh : {hypothesis}) : {goal} := by
  {proof}""")
        return name

    top = partition(V)
    lines.append(f"""theorem {prefix}Partition (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (hh : {hypothesis}) : {goal} :=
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
        for slab, wider in ((False, False), (True, False), (True, True)):
            batches, top = emit(out, slab, wider=wider)
            list(pool.map(test, batches))
            test(top)
