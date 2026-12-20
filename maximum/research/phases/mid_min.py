"""Build exact section minimum Lean tests and the associated cone partition."""

import math
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
import json

from barrier import (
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
from emit_barrier import sparse


def poly(v, signs, mode):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    H = diff(S, mul(t, t), 256, 625)
    G = diff(mul(t, t), S, 100, 17)
    N = {}
    for z in signs:
        f = lin([dot(x, z) for x in v])
        N = plus(N, mul(f, mul(f, f)), 1, math.prod(z))
    s = plus(plus(a, b), plus(c, d, mode, mode), 100, 1)
    B = plus(diff(plus(S, mul(s, s), 20000, 1), mul(s, t), 1, 200), mul(c, c), 48, 100)
    P = diff(mul(s, mul(S, N)), mul(B, mul(mul(a, b), mul(c, d))), 200, 1)
    return P, H, G


def verify(v, s, node):
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        return sum(verify(w, s, b) for w, b in zip(children(v, i, j, r, t), (l, u)))
    p, h, g = poly(v, s, 0 if node[0] == "negative" else node[0])
    if node[0] == "negative":
        assert node[1] in [0, 1] and max((h, g)[node[1]].values()) < 0
    else:
        _, den, q, r = node
        assert type(den) == int and den > 0
        for mult in (q, r):
            assert len({tuple(k) for k, c in mult}) == len(mult)
            assert all(
                type(c) == int
                and c > 0
                and len(k) == 4
                and list(k) == sorted(k)
                and all(0 <= i < 5 for i in k)
                for k, c in mult
            )
        a = mul(h, {tuple(k): c for k, c in q})
        b = mul(g, {tuple(k): c for k, c in r})
        assert min(diff(p, plus(a, b), den, 1).values()) >= 0
    return 1


def check():
    trees = json.loads((here / "mid_min.json").read_text())
    assert trees[0] is None and all(trees[1:])
    n = sum(verify(v, s, t) for (v, s), t in zip(roots[1:], trees[1:], strict=True))
    print(n, "section minimum leaves verified")
    return trees


HEADER = """namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
"""
END = "end Cube4Maximum.Subdivision"


def emit(dest):
    dest.mkdir(exist_ok=True, parents=True)
    trees = check()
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
            if tree[0] == "negative":
                mode, k, q, r = 0, 0, [], []
                (q, r)[tree[1]].append(([], 1))
            else:
                mode, k, q, r = tree
                # The Lean numerator includes one extra factor of the offset.
                t = lin([x[4] for x in v])

                def restore(m):
                    return list(mul(t, {tuple(key): value for key, value in m}).items())

                q, r = restore(q), restore(r)
            n = len(leaves)
            args = f"{points(v)} {ss} {mode} {k} {sparse(q)} {sparse(r)}"
            leaves.append(
                f"theorem midminleaf{n} : midMinTests {args} = true := by decide +kernel"
            )
            return f"midMinTested _ _ _ _ _ _ midminleaf{n}"
        _, i, j, p, q, l, r = tree
        call, left, right = split(v, i, j, p, q)
        a, b = node(left, l, s), node(right, r, s)
        name = f"midminbranch{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ midMinH x) (hg : 0 ≤ midMinG x) :
    ∃ r : ℝ, 0 ≤ midMinP x (num ({ss}.map liftI) x x x x) r := by
  rcases {call} with hl | hr
  · exact {a} x hl hn hh hg
  · exact {b} x hr hn hh hg""")
        return name

    for index, label in [(0, "Axis")]:
        lines.append(f"def midMin{label} : List Ray := {points(roots[index][0])}")
    goal = """(∃ r : ℝ, 0 ≤ midMinP x (total (allSigns.map liftI) x) r) ∨
      InCone (midMinAxis.map liftI) x"""
    names = [
        node(v, t, s) if t else None for (v, s), t in zip(roots, trees, strict=True)
    ]
    for i, ((v, _), name) in enumerate(zip(roots, names)):
        if name is None:
            lines.append(f"""theorem midminroot{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (_hn : x ≠ zero) (_hh : 0 ≤ midMinH x) (_hg : 0 ≤ midMinG x) : {goal} :=
  Or.inr hx""")
            continue
        lines.append(f"""theorem midminroot{i} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ midMinH x) (hg : 0 ≤ midMinG x) : {goal} := by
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
            return f"midminroot{i}"
        name = f"midminregion{next(branches)}"
        lines.append(f"""theorem {name} (x : Point ℝ) (hx : InCone ({points(v)}.map liftI) x)
    (hn : x ≠ zero) (hh : 0 ≤ midMinH x) (hg : 0 ≤ midMinG x) : {goal} := by
  {proof}""")
        return name

    top = partition(V)
    lines.append(f"""theorem midMinPartition (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4)
    (hn : x ≠ zero) (hh : 0 ≤ midMinH x) (hg : 0 ≤ midMinG x) : {goal} :=
  {top} x (sorted_start x hab hbc hcd hd ht) hn hh hg
#print axioms midMinPartition""")

    def write(name, imports, body):
        (dest / (name + ".lean")).write_bytes(
            (
                "\n".join(["import " + imp for imp in imports] + body + [END]) + "\n"
            ).encode()
        )

    batches = []
    for i in range(0, len(leaves), 10):
        name = f"MidMinBatch{i // 10:02}"
        batches.append(name)
        write(name, ["MidMinCheck"], [HEADER] + leaves[i : i + 10])
    top = "MidMinPartition"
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
