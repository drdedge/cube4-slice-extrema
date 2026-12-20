"""Exact quartic replay at the slab minimum transition.

The active fourth-power sum is N. Prove N <= 192 * 0.17157280 * abcd
between the two rational bounds on T²/S. Axis, pair and empty cones
are left for analytic handling. Optional --search writes a replacement
to the working directory using SciPy. Replay needs only the standard library.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "barrier"))
from barrier import *


def polys(v, signs):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    H = diff(S, mul(t, t), 68629151, 100000000)
    G = diff(mul(t, t), S, 100000000, 68629150)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        q = mul(f, f)
        N = diff(N, mul(q, q), 1, -m.prod(s))
    P = diff(mul(mul(a, b), mul(c, d)), N, 192 * 17157280, 100000000)
    return P, H, G


D = list(C(range(5), 4))
D2 = list(C(range(5), 2))


def net(p):
    return [p.get(k, 0) for k in D]


def lp(P, H, cd):
    import numpy as np
    from scipy.optimize import linprog

    keys = [k for k in D2 if cd[k]]
    rows = []
    for h in H:
        mat = [net(mul(h, {k: 1})) for k in keys]
        rows.extend(
            [
                [p] + [q[i] for q in mat]
                for i, p in enumerate(net(P))
                if p or any(q[i] for q in mat)
            ]
        )
    if not rows:
        raise ValueError("empty LP")
    A = np.array(rows, dtype=float)
    scale = max(abs(A[:, 0])) / max(abs(A[:, 1:]).ravel()) if mat else 1
    if not mat or not scale:
        return False
    A[:, 1:] *= scale
    A /= np.max(abs(A), axis=1)[:, None]
    res = linprog(
        [0] * len(mat) + [-1],
        np.column_stack([A[:, 1:], np.ones(len(A))]),
        A[:, 0],
        bounds=[(None, None)] * len(mat) + [(0, 1)],
        method="highs",
    )
    if not res.success:
        return False
    den = 10**8
    nums = [round(x * scale * den) for x in res.x[:-1]]
    if all(row[0] * den >= sum(x * y for x, y in zip(row[1:], nums)) for row in rows):
        return [den] + [
            [(k, sign * x) for k, x in zip(keys, nums) if sign * x > 0]
            for sign in (1, -1)
        ]
    return False


def edge(v, s, i, j, r, t, recurse):
    return ["edge", i, j, r, t] + [recurse(w, s) for w in children(v, i, j, r, t)]


def search(v, s, depth=0):
    p, h, g = polys(v, s)
    for k, f in enumerate([h, g]):
        if max(f.values()) < 0:
            return ["negative", k]
    if min(p.values()) >= 0:
        return [1, [], []]
    cert = lp(
        p,
        [h, {k: -u for k, u in g.items()}],
        mul(lin([r[2] for r in v]), lin([r[3] for r in v])),
    )
    if cert:
        return cert
    if depth >= 22:
        raise RuntimeError(f"Subdivision depth exhausted at {v}")
    i, j = max(
        E,
        key=lambda e: sum(
            (a / v[e[0]][0] - b / v[e[1]][0]) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return edge(v, s, i, j, v[j][0], v[i][0], lambda x, y: search(x, y, depth + 1))


def verify(v, s, node):
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        return sum(verify(w, s, b) for w, b in zip(children(v, i, j, r, t), (l, u)))
    p, h, g = polys(v, s)
    if node[0] == "negative":
        assert node[1] in [0, 1] and max((h, g)[node[1]].values()) < 0
    else:
        den, q, r = node
        assert type(den) == int and den > 0
        for mult in (q, r):
            assert len({tuple(k) for k, c in mult}) == len(mult)
            assert all(
                type(c) == int
                and c > 0
                and len(k) == 2
                and list(k) == sorted(k)
                and all(0 <= i < 5 for i in k)
                for k, c in mult
            )
        a = mul(h, {tuple(k): c for k, c in q})
        b = mul(g, {tuple(k): c for k, c in r})
        assert min(diff(p, plus(a, b), den, 1).values()) >= 0
    return 1


def check():
    trees = json.loads(Path(__file__).with_name("slab_min.json").read_text())
    assert len(trees) == len(roots) == 18
    assert [i for i, t in enumerate(trees) if t is None] == [0, 11, 17]
    n = sum(verify(v, s, node) for (v, s), node in zip(roots, trees) if node)
    assert n == 185
    print(n, "leaves verified for the degree-four bound")
    return trees


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        trees = [
            None if i in (0, 11, 17) else search(v, s) for i, (v, s) in enumerate(roots)
        ]
        assert sum(verify(v, s, t) for (v, s), t in zip(roots, trees) if t) == 185
        Path("slab_min.json").write_bytes(
            (json.dumps(trees, separators=(",", ":")) + "\n").encode()
        )
    else:
        check()
