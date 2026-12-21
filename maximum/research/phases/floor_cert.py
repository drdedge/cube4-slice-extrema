"""Exact replay for the four-cube slab minimum on [11/10, 5/3].

Each leaf chooses a positive linear approximation to twice the norm.
Only the optional search uses floating point. All tests are checked by
integer arithmetic before emission of Lean proofs.
"""

import json
import math as m
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "barrier"))
from barrier import C, E, children, diff, dot, lin, mul, plus, roots


def lp(P, H, v, mode, support=4):
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import linprog

    # On the symmetric cone retain only monomials that vanish to the
    # required order at the candidate orbit. Replay is independent of
    # this search heuristic.
    def off_orbit(r):
        return r[0] != r[support - 1] or (support == 3 and r[3] > 0)

    degree = 7 if support == 2 else 9
    D = list(C(range(5), degree))
    K = [
        k
        for k in C(range(5), degree - 2)
        if any(v[i][3] for i in k)
        and sum(v[i][2] > 0 for i in k) >= 1
        and (mode or sum(off_orbit(v[i]) for i in k) >= (3 if support == 2 else 2))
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


def poly(v, signs, coeff):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    T = mul(t, t)
    h = diff(T, S, 10000, 12100)
    g = diff(S, T, 25, 9)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        q = mul(f, f)
        N = plus(N, mul(q, q), 1, m.prod(s))
    A = mul(mul(a, b), mul(c, d))
    j = 1000
    l = lin([sum(x * y for x, y in zip(coeff, r)) for r in v])
    X = plus(S, T, 4, 1)
    basis = plus(mul(X, X), mul(S, T), 1, 16)

    H = diff(mul(l, basis), mul(mul(t, X), plus(S, mul(l, l), 4 * j * j, 1)), j, 2)
    z = diff(S, mul(l, l), 4 * j * j, 1)
    H = plus(H, mul(diff(t, l, 1100 * j, 254), mul(z, z)), 1000 * j**3, 1)
    H = diff(H, mul(mul(l, S), mul(diff(a, d), diff(a, d))), 100000, 1000 * j**4)
    return diff(mul(A, H), mul(mul(l, mul(S, S)), N), 16, 100000000 * j**4), h, g


def run(v, s, n=0):
    w = [sum(r[i] / sum(r) for r in v) for i in range(4)]
    for mode in [0, 1]:
        coeff = (
            [int(2000 * z / m.sqrt(sum(x * x for x in w))) for z in w]
            if mode
            else [1000] * 4
        )
        p, h, g = poly(v, s, coeff)
        for i, f in enumerate([h, g]):
            if max(f.values()) < 0:
                return ["negative", i]
        if min(p.values()) >= 0:
            return [1, [], [], coeff]
        q = lp(p, [h, g], v, mode)
        if q:
            return q + [coeff]
    if n >= 24:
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
        _, i, j, r, t, left, right = node
        return sum(
            verify(w, s, b)
            for w, b in zip(children(v, i, j, r, t), (left, right), strict=True)
        )
    if node[0] == "negative":
        _, h, g = poly(v, s, [1000] * 4)
        assert node[1] in [0, 1] and max((h, g)[node[1]].values()) < 0
        return 1
    den, q, r, coeff = node
    assert (
        len(coeff) == 4
        and coeff[0] > 0
        and all(type(c) == int and c >= 0 for c in coeff)
    )
    assert sum(c * c for c in coeff) <= 4000000
    p, h, g = poly(v, s, coeff)
    assert type(den) == int and den > 0

    def multiplier(u):
        terms = {tuple(k): c for k, c in u}
        assert len(terms) == len(u)
        assert all(
            len(k) == 7
            and sorted(k) == list(k)
            and all(0 <= i < 5 for i in k)
            and type(c) == int
            and c > 0
            for k, c in terms.items()
        )
        return terms

    assert (
        min(diff(p, plus(mul(h, multiplier(q)), mul(g, multiplier(r))), den).values())
        >= 0
    )
    return 1


def check(search=False):
    trees = (
        [run(v, s) for v, s in roots[:-1]] + [None]
        if search
        else json.loads(Path(__file__).with_name("floor.json").read_text())
    )
    assert len(trees) == len(roots) == 18 and trees[-1] is None
    n = sum(verify(v, s, t) for (v, s), t in zip(roots[:-1], trees[:-1], strict=True))
    print(n, "leaves verified for the slab minimum")
    return trees


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        Path("floor.json").write_bytes(
            (json.dumps(check(True), separators=(",", ":")) + "\n").encode()
        )
    else:
        check()
