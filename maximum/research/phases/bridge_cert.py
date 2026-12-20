"""Exact replay of the diagonal comparison on 4/23 ≤ t ≤ 129/500.

The polynomial is homogeneous of degree eight. Mode selects a linear
approximation to twice the norm, with denominator j. The K=21 correction
requires L/j ≥ 7/5 on the normalised cone. The Lean checker verifies this
coefficient comparison again, as well as all multipliers and subdivisions.
"""

import json
import math as m
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "barrier"))
from barrier import C, E, children, diff, dot, lin, mul, plus, roots


def lp(P, H, v, mode):
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog

    D = list(C(range(5), 8))
    K = [
        k
        for k in C(range(5), 6)
        if any(v[i][3] for i in k)
        and sum(v[i][2] > 0 for i in k) >= 2
        and (mode or sum(v[i][0] != v[i][3] for i in k) >= 2)
    ]
    idx = {k: i for i, k in enumerate(D)}
    rows, cols, data = [], [], []
    for j, h in enumerate(H):
        for i, k in enumerate(K):
            for e, r in h.items():
                if r:
                    rows.append(idx[tuple(sorted(k + e))])
                    cols.append(j * len(K) + i)
                    data.append(r)
    A = sp.csr_matrix((data, (rows, cols)), shape=(len(D), 2 * len(K)), dtype=float)

    def weight(k):
        return m.prod(max(1, v[i][0]) for i in k)

    w = np.array([weight(k) for k in D], float)
    p = np.array([P.get(k, 0) for k in D], float) / w
    scale = np.array(
        [
            weight(k) / max(abs(r) / (weight(e)) for e, r in h.items())
            for h in H
            for k in K
        ]
    )
    size = max(abs(p)) / 100000
    scale *= size
    A = sp.diags(1 / w) @ A @ sp.diags(scale)
    p /= size
    A *= 1 / size
    res = linprog(np.ones(len(scale)), A, p - 1e-5 * abs(p), method="highs")
    if not res.success:
        return False
    for den in [1, 10**4, 10**10]:
        Q = [
            [(k, z) for k, x in zip(K, xx) if (z := round(x * den)) > 0]
            for xx in np.split(res.x * scale, 2)
        ]
        R = diff(diff(P, mul(H[0], dict(Q[0])), den), mul(H[1], dict(Q[1])))
        if min(R.values()) >= 0:
            return [den, *Q]
    return False


def pb(v, signs, mode):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    H = diff(mul(t, t), S, 529, 16)
    G = diff(S, mul(t, t), 16641, 250000)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        N = plus(N, mul(f, mul(f, f)), 1, m.prod(s))
    A = mul(mul(a, b), mul(c, d))
    l = [
        plus(plus(a, b), plus(c, d)),
        plus(plus(plus(a, b), c), d, 11, 6),
        plus(a, b, 7, 7),
    ][mode]
    j = [1, 10, 5][mode]
    L = mul(l, l)
    B = diff(mul(L, S), mul(L, L), 384 * j**2, 32)
    B = plus(
        diff(B, mul(mul(t, t), plus(L, S, 1, 4 * j**2)), 1, 192 * j**2),
        mul(l, mul(t, mul(t, t))),
        1,
        384 * j**3,
    )
    z = diff(S, L, 4 * j**2, 1)
    K = 21 if min(diff(L, S, 25, 49 * j**2).values()) >= 0 else 16
    B = diff(
        plus(B, mul(z, z), 10000, 10000 * K),
        mul(S, mul(diff(a, d), diff(a, d))),
        1,
        j**4,
    )
    return diff(mul(A, B), mul(mul(l, mul(S, S)), N), 1, 80000 * j**3), H, G, K


def run(v, s, n=0):
    for mode in [0, 1, 2]:
        p, h, g, K = pb(v, s, mode)
        if min(p.values()) >= 0:
            return [1, [], [], mode, K]
        q = lp(p, [h, g], v, mode)
        if q:
            return q + [mode, K]
    if n >= 30:
        raise ValueError(v)
    i, j = max(
        E,
        key=lambda e: sum(
            (a / sum(v[e[0]]) - b / sum(v[e[1]])) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return ["edge", i, j, 1, 1] + [run(w, s, n + 1) for w in children(v, i, j, 1, 1)]


def verify(v, s, node):
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        return sum(verify(w, s, b) for w, b in zip(children(v, i, j, r, t), (l, u)))
    den, q, r, mode, K = node
    assert mode in range(3) and type(den) == int and den > 0
    p, h, g, k = pb(v, s, mode)
    assert K == k

    def multiplier(poly):
        terms = {tuple(key): x for key, x in poly}
        assert len(terms) == len(poly)
        assert all(
            len(key) == 6
            and tuple(sorted(key)) == key
            and all(i in range(5) for i in key)
            and type(x) == int
            and x > 0
            for key, x in terms.items()
        )
        return terms

    residual = diff(p, plus(mul(h, multiplier(q)), mul(g, multiplier(r))), den)
    assert min(residual.values()) >= 0
    return 1


def check(search=False):
    trees = (
        [run(v, s) for v, s in roots]
        if search
        else json.loads(Path(__file__).with_name("bridge.json").read_text())
    )
    n = sum(verify(v, s, b) for (v, s), b in zip(roots, trees, strict=True))
    assert n == 75
    print(n, "leaves verified for the diagonal")
    return trees


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        Path("bridge.json").write_bytes(
            (json.dumps(check(True), separators=(",", ":")) + "\n").encode()
        )
    else:
        check()
