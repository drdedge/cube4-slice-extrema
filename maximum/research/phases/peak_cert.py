"""Replay the pair bound for S/13 ≤ T² ≤ S.

Let u = 3(a+b)+c+d, B = (u+3T)²+18(S−T²) and N be the signed
cubic sum. Then B−6u(T+√(2S−T²)) is a square. Each leaf proves
1000 u³(576 u abcd−BN) ≥ abcd c² (13T²−S) by subtracting
nonnegative sextic multiples of 13T²−S and S−T² before comparing
coefficients. The offset factor in Lean is common to both sides.

The optional --search mode needs NumPy and SciPy. Run it from a
scratch directory to write a new peak.json there.
"""

import json
import math as m
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "barrier"))
from barrier import C, E, children, diff, dot, lin, mul, plus, roots


def polys(v, signs):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    H = diff(mul(t, t), S, 13)
    G = diff(S, mul(t, t), 1, 1)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        N = diff(N, mul(f, mul(f, f)), 1, -m.prod(s))
    abcd = mul(mul(a, b), mul(c, d))
    u = plus(plus(a, b), plus(c, d), 3)
    w = plus(u, t, 1, 3)
    B = plus(mul(w, w), diff(S, mul(t, t)), 1, 18)
    P = diff(mul(u, abcd), mul(B, N), 576)
    return diff(mul(P, mul(u, mul(u, u))), mul(mul(abcd, mul(c, c)), H), 1000), H, G


def lp(P, H, v):
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog

    D = list(C(range(5), 8))
    K = [
        k
        for k in C(range(5), 6)
        if any(v[i][3] for i in k) and sum(v[i][2] > 0 for i in k) >= 2
    ]
    idx = {k: i for i, k in enumerate(D)}
    rows = []
    cols = []
    data = []
    for j, h in enumerate(H):
        for i, k in enumerate(K):
            for e, r in h.items():
                if r:
                    rows.append(idx[tuple(sorted(k + e))])
                    cols.append(j * len(K) + i)
                    data.append(r)
    A = sp.csr_matrix((data, (rows, cols)), shape=(len(D), 2 * len(K)), dtype=float)
    p = np.array([P.get(k, 0) for k in D], float)
    scale = 10000
    tie = v.index((2, 2, 2, 1, 1)) if (2, 2, 2, 1, 1) in v else -1
    slack = np.array([abs(x) if k.count(tie) < 7 else 0 for x, k in zip(p, D)])
    res = linprog(np.ones(2 * len(K)), A, (p - 0.0001 * slack) / scale, method="highs")
    if not res.success:
        return False
    den = 10
    Q = [
        [(k, round(x * scale * den)) for k, x in zip(K, xx) if x > 0]
        for xx in np.split(res.x, 2)
    ]
    R = diff(diff(P, mul(H[0], dict(Q[0])), den), mul(H[1], dict(Q[1])))
    if min(R.values()) < 0:
        return False
    return [den, *Q]


def search(v, s, n=0):
    # Insert the tie ray (2,2,2,1,1) before fitting multipliers.
    if (1, 1, 1, 0, 1) in v and (1, 1, 1, 1, 0) in v:
        i, j = sorted([v.index(x) for x in [(1, 1, 1, 0, 1), (1, 1, 1, 1, 0)]])
        return ["edge", i, j, 1, 1] + [
            search(w, s, n + 1) for w in children(v, i, j, 1, 1)
        ]
    p, h, g = polys(v, s)
    if not s:
        a, b, c, d, _t = map(lin, zip(*v))
        return [
            1,
            [],
            [
                (k, 13 * x)
                for k, x in mul(mul(mul(a, b), mul(c, d)), mul(c, c)).items()
                if x
            ],
        ]
    if min(p.values()) >= 0:
        return [1, [], []]
    r = lp(p, [h, g], v)
    if r:
        return r
    if n >= 8:
        raise ValueError(v)
    i, j = max(
        E,
        key=lambda e: sum(
            (a / v[e[0]][0] - b / v[e[1]][0]) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return ["edge", i, j, v[j][0], v[i][0]] + [
        search(w, s, n + 1) for w in children(v, i, j, v[j][0], v[i][0])
    ]


def verify(v, s, node):
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        return sum(verify(w, s, b) for w, b in zip(children(v, i, j, r, t), (l, u)))
    p, h, g = polys(v, s)
    den, q, r = node
    assert type(den) == int and den > 0
    for mult in (q, r):
        assert len({tuple(k) for k, c in mult}) == len(mult)
        assert all(
            type(c) == int
            and c > 0
            and len(k) == 6
            and list(k) == sorted(k)
            and all(0 <= i < 5 for i in k)
            for k, c in mult
        )
    a = mul(h, {tuple(k): c for k, c in q})
    b = mul(g, {tuple(k): c for k, c in r})
    assert min(diff(p, plus(a, b), den, 1).values()) >= 0
    return 1


def check():
    trees = json.loads(Path(__file__).with_name("peak.json").read_text())
    n = sum(verify(v, s, node) for (v, s), node in zip(roots, trees, strict=True))
    assert n == 28
    print(n, "leaves verified")
    return trees


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        trees = [search(v, s) for v, s in roots]
        assert (
            sum(verify(v, s, b) for (v, s), b in zip(roots, trees, strict=True)) == 28
        )
        Path("peak.json").write_bytes(
            (json.dumps(trees, separators=(",", ":")) + "\n").encode()
        )
    else:
        check()
