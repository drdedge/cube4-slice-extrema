"""Deep diagonal section bound on 1.4 ≤ t ≤ 1.7.

The correction term uses 2(l/j)^2+4(l/j)(a+b+c+d) ≥ 6T².
Run --search from a scratch directory to rebuild crest.json.
"""

import json
import math as m
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
from barrier import E, children, diff, dot, lin, mul, plus, roots
from bridge_cert import lp


def pb(v, signs, mode):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    H = diff(mul(t, t), S, 100, 196)
    G = diff(S, mul(t, t), 289, 100)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        N = plus(N, mul(f, mul(f, f)), 1, m.prod(s))
    A = mul(mul(a, b), mul(c, d))
    l = [
        plus(plus(a, b), plus(c, d)),
        plus(plus(plus(a, b), c), d, 11, 6),
        plus(a, b, 7, 7),
        plus(plus(a, b), c, 15, 11),
    ][mode]
    j = [1, 10, 5, 12][mode]
    L = mul(l, l)
    B = diff(
        mul(plus(S, mul(t, t), 8, 6), plus(L, S, 1, 4 * j * j)),
        mul(mul(l, t), plus(S, mul(t, t), 12, 1)),
        j * j,
        4 * j**3,
    )
    z = diff(S, L, 4 * j * j, 1)
    B = diff(
        diff(B, mul(z, z), 10000, 20000), mul(S, mul(diff(a, d), diff(a, d))), 1, j**4
    )
    return (
        diff(mul(A, B), mul(mul(l, mul(S, S)), N), 4, 10000 * j**3),
        H,
        G,
        diff(
            plus(L, mul(l, plus(plus(a, b), plus(c, d))), 2, 4 * j),
            mul(t, t),
            1,
            6 * j**2,
        ),
    )


def run(v, s, n=0):
    for mode in [0, 1, 2, 3]:
        p, h, g, correction = pb(v, s, mode)
        for i, offset in enumerate([h, g]):
            if max(offset.values()) < 0:
                return ["negative", i]
        if min(correction.values()) < 0:
            continue
        if min(p.values()) >= 0:
            return [1, [], [], mode]
        q = lp(p, [h, g], v, mode)
        if q:
            return [*q, mode]
    if n >= 10:
        raise ValueError(v)
    i, j = max(
        E,
        key=lambda e: sum(
            (a / sum(v[e[0]]) - b / sum(v[e[1]])) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return ["edge", i, j, 1, 1] + [run(w, s, n + 1) for w in children(v, i, j, 1, 1)]


def verify(v, s, node):
    if not s:
        assert node is None
        return 0
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        return sum(verify(w, s, b) for w, b in zip(children(v, i, j, r, t), (l, u)))
    if node[0] == "negative":
        assert node[1] in [0, 1] and max(pb(v, s, 0)[node[1] + 1].values()) < 0
        return 1
    den, q, r, mode = node
    assert mode in range(4) and type(den) == int and den > 0
    p, h, g, corr = pb(v, s, mode)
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


def check(search=False):
    trees = (
        [run(v, s) if s else None for v, s in roots]
        if search
        else json.loads(Path(__file__).with_name("crest.json").read_text())
    )
    n = sum(verify(v, s, b) for (v, s), b in zip(roots, trees, strict=True))
    assert n == 46
    print(n, "leaves verified for the diagonal")
    return trees


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        Path("crest.json").write_bytes(
            (json.dumps(check(True), separators=(",", ":")) + "\n").encode()
        )
    else:
        check()
