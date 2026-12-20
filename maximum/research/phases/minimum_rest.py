"""Exact comparison with the least of the equal pair, triple and diagonal.

The offset cuts are on 10000*T²/S. Each mode uses a linear form l/100
and an error term vanishing only on its candidate orbit. A leaf may use
any of the three comparisons. A denominator of zero excludes the whole
leaf by one of the two offset tests. Run --search from a scratch directory.
"""

import json
import math as m
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here),str(here.parent/'barrier')]
from barrier import E, children, diff, dot, lin, mul, plus, roots
from bridge_cert import lp


def weights(mode, k):
    return k if type(k) == tuple else (100,) * mode + (k,) * (4 - mode)


def poly(v, signs, mode, k, lo, hi):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    T = mul(t, t)
    H = diff(T, S, 10000, lo)
    G = diff(S, T, hi, 10000)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        N = plus(N, mul(f, mul(f, f)), 1, m.prod(s))
    A = mul(mul(a, b), mul(c, d))
    l = lin([sum(x * y for x, y in zip(u, weights(mode, k))) for u in v])
    j = 100
    L = mul(l, l)
    z = diff(S, L, mode * j * j, 1)
    delta = diff(a, [None, None, b, c, d][mode])
    next_coord = c if mode == 2 else d
    error = mul(delta, delta)
    if mode != 4:
        error = plus(error, mul(next_coord, next_coord))
    if mode == 2:
        B = mul(S, diff(plus(L, S, 1, 2 * j * j), mul(l, t), 1, 2 * j))
        B = diff(B, mul(z, z), 50 * j * j, 4)
    if mode == 3:
        B = diff(
            mul(plus(S, T, 3, 1), plus(L, S, 1, 3 * j * j)),
            mul(S, mul(l, t)),
            3,
            36 * j,
        )
        B = diff(B, mul(z, z), 625 * j * j, 400)
    if mode == 4:
        B = plus(
            mul(diff(S, T, 4, 6), plus(L, S, 1, 4 * j * j)),
            mul(mul(l, t), T),
            1,
            12 * j,
        )
        B = plus(B, mul(z, z), 9 * j * j, 2)
    scale = {2: 100, 3: 10000, 4: 108}[mode]
    P = diff(mul(l, mul(mul(S, S), N)), mul(A, B), scale * j**3, 48)
    P = diff(P, mul(A, mul(S, error)), 10000, 48 * scale * j**4)
    return P, H, G


modes = [
    (4, 0),
    (3, 0),
    (2, 25),
    (3, 10),
    (3, 20),
    (4, (115, 115, 115, 20)),
    (3, (87, 87, 87, 87)),
    (3, 25),
    (2, 40),
    (3, (122, 122, 50, 20)),
    (3, (110, 110, 80, 30)),
    (2, 45),
    (3, (140, 140, 0, 0)),
    (4, (141, 141, 0, 0)),
    (4, (180, 87, 0, 0)),
    (4, (199, 19, 0, 0)),
    (3, 15),
    (4, (115, 115, 115, 15)),
]


def test(v, s, lo, hi):
    for i, (mode, k) in enumerate(modes):
        p, h, g = poly(v, s, mode, k, lo, hi)
        if max(h.values()) < 0:
            return ["negative", 0]
        if max(g.values()) < 0:
            return ["negative", 1]
        if min(p.values()) >= 0:
            return [i, 1, [], []]
        cert = lp(p, [h, g], v, 1)
        if cert:
            return [i, *cert]


def run(v, s, lo=4096, hi=10000, n=0):
    out = test(v, s, lo, hi)
    if out:
        return out
    for mid in (6561, 4225, 6724):
        if lo < mid < hi:
            return ["offset", mid, run(v, s, lo, mid, n), run(v, s, mid, hi, n)]
    if n >= 14:
        raise ValueError(v, lo, hi)
    i, j = max(
        E,
        key=lambda e: sum(
            (a / v[e[0]][0] - b / v[e[1]][0]) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return ["edge", i, j, v[j][0], v[i][0]] + [
        run(w, s, lo, hi, n + 1) for w in children(v, i, j, v[j][0], v[i][0])
    ]


def verify(v, s, tr, lo=4096, hi=10000):
    if tr[0] == "edge":
        _, i, j, p, q, left, right = tr
        return sum(
            verify(w, s, u, lo, hi)
            for w, u in zip(children(v, i, j, p, q), (left, right))
        )
    if tr[0] == "offset":
        _, mid, left, right = tr
        assert lo < mid < hi
        return verify(v, s, left, lo, mid) + verify(v, s, right, mid, hi)
    if tr[0] == "negative":
        _, h, g = poly(v, s, 4, 0, lo, hi)
        assert max([h, g][tr[1]].values()) < 0
        return 1
    idx, den, mult1, mult2 = tr
    mode, k = modes[idx]
    p, h, g = poly(v, s, mode, k, lo, hi)
    assert type(den) == int and den > 0
    l = lin([sum(x * y for x, y in zip(u, weights(mode, k))) for u in v])
    a, b, c, d, _ = map(lin, zip(*v))
    sq = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    assert min(l.values()) >= 0
    assert min(diff(mul(l, l), sq, 1, 10000).values()) >= 0
    assert min(diff(sq, mul(l, l), 160000 if mode == 4 else 40000).values()) >= 0

    def multiplier(terms):
        p = {tuple(k): x for k, x in terms}
        assert len(terms) == len(p)
        assert all(
            type(x) == int
            and x > 0
            and len(k) == 6
            and tuple(sorted(k)) == k
            and all(i in range(5) for i in k)
            for k, x in p.items()
        )
        return p

    residual = diff(p, plus(mul(h, multiplier(mult1)), mul(g, multiplier(mult2))), den)
    assert min(residual.values()) >= 0
    return 1


def check(search=False):
    name = "minimum_rest.json"
    trees = (
        [None] + [run(v, s) for v, s in roots[1:-1]] + [None]
        if search
        else json.loads(Path(__file__).with_name(name).read_text())
    )
    assert [i for i, t in enumerate(trees) if t is None] == [0, 17]
    n = sum(verify(v, s, t) for (v, s), t in zip(roots, trees, strict=True) if t)
    print(n, "leaves verified")
    if search:
        Path(name).write_bytes(
            (json.dumps(trees, separators=(",", ":")) + "\n").encode()
        )
    return trees


if __name__ == "__main__":
    check(sys.argv[1:] == ["--search"])
