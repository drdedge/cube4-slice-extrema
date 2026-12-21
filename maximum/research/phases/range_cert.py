"""Check the disjunctive maximum bounds on 1.07 ≤ t ≤ 1.4.

The equal triple competes with the equal pair below 1.29 and the
diagonal above it. Only --search needs NumPy and SciPy.
"""

import json
import math as m
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
from barrier import E, children, diff, dot, lin, mul, plus, roots
from bridge_cert import lp
from crest_cert import pb as diagonal

TRIPLE = [((1, 1, 1, 0), 1), ((7, 7, 7, 7), 8), ((6, 6, 0, 0), 5)]


def pb(v, signs, mode, tri):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    H = diff(mul(t, t), S, 10000, 16641)
    G = diff(S, mul(t, t), 19600, 10000)
    if not tri:
        p, _, _, corr = diagonal(v, signs, mode)
        return p, H, G, corr
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        N = plus(N, mul(f, mul(f, f)), 1, m.prod(s))
    A = mul(mul(a, b), mul(c, d))
    coef, j = TRIPLE[mode]
    l = lin([sum(x * y for x, y in zip(ray, coef)) for ray in v])
    L = mul(l, l)
    B = diff(
        mul(plus(S, mul(t, t), 3, 1), plus(L, S, 1, 3 * j * j)),
        mul(mul(l, t), S),
        j * j,
        12 * j**3,
    )
    z = diff(S, L, 3 * j * j, 1)
    B = diff(
        diff(B, mul(z, z), 10000, 7000),
        mul(S, plus(mul(diff(a, c), diff(a, c)), mul(d, d))),
        1,
        j**4,
    )
    return (
        diff(mul(A, B), mul(mul(l, mul(S, S)), N), 9, 10000 * j**3),
        H,
        G,
        diff(L, S, 1, j * j),
    )


def run(v, s, n=0):
    for tri in [True, False]:
        for mode in range(3 if tri else 4):
            p, h, g, corr = pb(v, s, mode, tri)
            for i, offset in enumerate([h, g]):
                if max(offset.values()) < 0:
                    return ["negative", i]
            if min(corr.values()) < 0:
                continue
            if min(p.values()) >= 0:
                return [1, [], [], mode, tri]
            q = lp(p, [h, g], v, tri or mode)
            if q:
                return [*q, mode, tri]
    if n >= 24:
        raise ValueError(v)
    i, j = max(
        E,
        key=lambda e: sum(
            (a / sum(v[e[0]]) - b / sum(v[e[1]])) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return ["edge", i, j, 1, 1] + [run(w, s, n + 1) for w in children(v, i, j, 1, 1)]


def verify(v, s, node, poly=pb):
    if not s:
        assert node is None
        return 0
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        return sum(
            verify(w, s, b, poly) for w, b in zip(children(v, i, j, r, t), (l, u))
        )
    if node[0] == "negative":
        assert node[1] in [0, 1] and max(poly(v, s, 0, True)[node[1] + 1].values()) < 0
        return 1
    den, q, r, mode, tri = node
    assert mode in range(3 if tri else 4) and type(den) == int and den > 0
    p, h, g, corr = poly(v, s, mode, tri)
    assert min(corr.values()) >= 0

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


PAIR = [((1, 1, 0, 0), 1), ((4, 4, 4, 0), 5), ((7, 7, 7, 7), 10)]


def handoff(high):
    def comparison(v, signs, mode, tri):
        assert type(mode) is int and mode in range(len(PAIR)) and type(tri) is bool
        a, b, c, d, t = map(lin, zip(*v))
        S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
        H = diff(mul(t, t), S, 10000, 13456 if high else 11449)
        G = diff(S, mul(t, t), 16641 if high else 13456, 10000)
        if tri:
            p, _, _, side = pb(v, signs, mode, True)
            return p, H, G, side
        N = {}
        for sign in signs:
            f = lin([dot(u, sign) for u in v])
            N = plus(N, mul(f, mul(f, f)), 1, m.prod(sign))
        A = mul(mul(a, b), mul(c, d))
        coeff, j = PAIR[mode]
        l = lin([sum(x * y for x, y in zip(ray, coeff)) for ray in v])
        L = mul(l, l)
        B = mul(S, diff(plus(L, S, 1, 2 * j * j), mul(l, t), j * j, 2 * j**3))
        z = diff(S, L, 2 * j * j, 1)
        B = diff(
            diff(B, mul(z, z), 10000, 2400),
            mul(S, plus(mul(diff(a, b), diff(a, b)), mul(c, c))),
            1,
            j**4,
        )
        return (
            diff(mul(A, B), mul(mul(l, mul(S, S)), N), 24, 10000 * j**3),
            H,
            G,
            diff(L, S, 100, 49 * j * j),
        )

    name = "handoff_high.json" if high else "handoff_low.json"
    trees = json.loads(Path(__file__).with_name(name).read_text())
    n = sum(verify(v, s, b, comparison) for (v, s), b in zip(roots, trees, strict=True))
    assert n == (55 if high else 17)
    print(n, "leaves verified for", name, flush=True)
    return trees


def check(search=False):
    trees = (
        [run(v, s) if s else None for v, s in roots]
        if search
        else json.loads(Path(__file__).with_name("range.json").read_text())
    )
    n = sum(verify(v, s, b) for (v, s), b in zip(roots, trees, strict=True))
    assert n == 74
    print(n, "leaves verified for the triple or diagonal")
    return trees


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        Path("range.json").write_bytes(
            (json.dumps(check(True), separators=(",", ":")) + "\n").encode()
        )
    else:
        check()
