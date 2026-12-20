"""Exact replay for the slab maximum on 90 S ≤ 100 T² ≤ 100 S.

Each leaf either excludes the offset or proves
S N₄ ≥ abcd (96 (S − T²) + c²). The nonnegative terms removed from
the difference are quartic multiples of the two offset inequalities
and, near the axis, a multiple of a square. Roots 11 and 17 are
handled separately. Only the optional --search needs NumPy and
SciPy. Run it in a scratch directory to write a fresh high.json.
"""

import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "barrier"))
from barrier import C, E, children, diff, dot, lin, mul, plus, roots


def polys(v, signs):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    H = diff(mul(t, t), S, 100, 90)
    G = diff(S, mul(t, t), 1, 1)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        N = diff(N, mul(mul(f, f), mul(f, f)), 1, -math.prod(s))
    abcd = mul(mul(a, b), mul(c, d))
    return diff(mul(S, N), mul(abcd, plus(G, mul(c, c), 96))), H, G


axis = (1, 0, 0, 0, 1)


def lp(P, H, v):
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog

    D = list(C(range(5), 6))
    K = [
        k
        for k in C(range(5), 4)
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
    scale = 100
    slack = abs(p)
    res = linprog(np.ones(2 * len(K)), A, (p - 0.0001 * slack) / scale, method="highs")
    if not res.success:
        return False
    den = 10000
    Q = [
        [(k, round(x * scale * den)) for k, x in zip(K, xx) if x > 0]
        for xx in np.split(res.x, 2)
    ]
    R = diff(diff(P, mul(H[0], dict(Q[0])), den), mul(H[1], dict(Q[1])))
    if min(R.values()) < 0:
        return False
    return [den, *Q]


def adjust(v, i, p):
    """Complete the square at the axis on roots 8 and 10.

    In the original cone coordinates X is twice the axis coefficient
    and Y twice the coefficient of (1,1,0,0,0). The terms involving
    X Y² cancel after subtracting 12 cd (Y² − X L)².
    """
    _, _, c, d, _ = map(lin, zip(*v))
    X = lin([a - b - c - d + t for a, b, c, d, t in v])
    Y = lin([2 * (b - c) if i == 8 else a + b - c - d - t for a, b, c, d, t in v])
    L = lin([t - a + b for a, b, c, d, t in v])
    W = diff(mul(Y, Y), mul(X, L))
    return (
        diff(p, mul(mul(c, d), mul(W, W)), 1, 12),
        [(k, x) for k, x in mul(c, d).items() if x],
        [(k, x) for k, x in W.items() if x],
    )


def solve(v, s, i):
    p, h, g = polys(v, s)
    if max(h.values()) < 0:
        return ["negative", 0]
    if max(g.values()) < 0:
        return ["negative", 1]
    for opt in range(2 if i in [8, 10] else 1):
        if opt:
            p, m, w = adjust(v, i, p)
        cert = [1, [], []] if min(p.values()) >= 0 else lp(p, [h, g], v)
        if cert:
            if opt:
                cert.append([[[(k, x * 12 * cert[0]) for k, x in m], w]])
            return cert
    return False


def search(v, s, i, n=0):
    cert = solve(v, s, i)
    if cert:
        return cert

    def split(j, k, r, t):
        if j > k:
            j, k, r, t = k, j, t, r
        return ["edge", j, k, r, t] + [
            search(w, s, i, n + 1) for w in children(v, j, k, r, t)
        ]

    if n >= 18:
        raise ValueError(v)
    # Isolate the axis by moving the other rays towards it. On roots
    # 2 and 5 first separate competing monomials in the transverse rays.
    if axis in v:
        j = v.index(axis)
        if i in [2, 5] and n == 0:
            return split(0, 3, 1, 1)
        if i == 2 and n == 1 and v[3] == roots[i][0][3]:
            return split(2, 3, 1, 1)
        if i == 10:
            return split(0, 1 + n % 4, 16, 1)
        k = max((k for k in range(5) if k != j), key=lambda k: v[k][1] / v[k][0])
        return split(j, k, 16 if i == 8 else 32 * v[k][1], 1)
    j, k = max(
        E,
        key=lambda e: sum(
            (a / v[e[0]][0] - b / v[e[1]][0]) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return split(j, k, v[k][0], v[j][0])


def verify(v, s, node):
    if not __debug__:
        raise RuntimeError("Replay needs Python assertions enabled")
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        assert all(type(x) == int for x in (i, j, r, t))
        return sum(verify(w, s, b) for w, b in zip(children(v, i, j, r, t), (l, u)))
    p, h, g = polys(v, s)
    if node[0] == "negative":
        assert node[1] in [0, 1] and max((h, g)[node[1]].values()) < 0
        return 1
    den, q, r, *extra = node
    assert type(den) == int and den > 0 and len(extra) <= 1

    def poly(raw, degree, positive=True):
        data = {tuple(k): x for k, x in raw}
        assert len(data) == len(raw)
        for k, x in data.items():
            assert len(k) == degree
            assert (
                all(type(i) == int and 0 <= i < 5 for i in k) and tuple(sorted(k)) == k
            )
            assert type(x) == int and (not positive or x > 0)
        return data

    rem = diff(p, plus(mul(h, poly(q, 4)), mul(g, poly(r, 4))), den)
    for m, w in extra[0] if extra else []:
        sq = poly(w, 2, False)
        rem = diff(rem, mul(poly(m, 2), mul(sq, sq)))
    assert min(rem.values()) >= 0
    return 1


def check():
    trees = json.loads(Path(__file__).with_name("high.json").read_text())
    assert len(trees) == 18 and [i for i, x in enumerate(trees) if x is None] == [
        11,
        17,
    ]
    leaves = sum(
        verify(v, s, t) for (v, s), t in zip(roots, trees, strict=True) if t is not None
    )
    assert leaves == 96
    print(leaves, "verified leaves")
    return trees


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        trees = [
            None if i in (11, 17) else search(v, s, i) for i, (v, s) in enumerate(roots)
        ]
        assert (
            sum(verify(v, s, t) for (v, s), t in zip(roots, trees, strict=True) if t)
            == 96
        )
        Path("high.json").write_bytes(
            (json.dumps(trees, separators=(",", ":")) + "\n").encode()
        )
    else:
        check()
