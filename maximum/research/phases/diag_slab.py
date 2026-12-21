"""Diagonal slab certificates at offsets 23/100 through 82/100."""

import json
import math as m
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
from barrier import E, children, diff, dot, lin, mul, plus, roots
from bridge_cert import lp

WEIGHTS = [
    (100, 100, 100, 100),
    (115, 115, 115, 0),
    (141, 141, 0, 0),
    (180, 87, 0, 0),
    (160, 120, 0, 0),
    (199, 19, 0, 0),
    (135, 135, 42, 42),
    (133, 133, 67, 0),
    (111, 111, 111, 55),
    (109, 109, 109, 65),
    (152, 75, 75, 75),
]
LOW = (23, 54, 3425, 19886)
HIGH = (54, 82, 7952, 4361)


def pb(v, signs, mode, interval):
    lo, hi, Acoef, Bcoef = interval
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    T = mul(t, t)
    H = diff(T, S, 10000, lo**2)
    G = diff(S, T, hi**2, 10000)
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        q = mul(f, f)
        N = plus(N, mul(q, q), 1, m.prod(s))
    A = mul(mul(a, b), mul(c, d))
    L = lin([sum(x * y for x, y in zip(u, WEIGHTS[mode])) for u in v])
    z = diff(S, mul(L, L), 40000, 1)
    R = plus(mul(mul(t, L), diff(S, T, 8, 4)), mul(T, T), 1, 300)
    B = plus(R, mul(z, plus(S, T, Acoef, Bcoef)), 1000000, 1)
    B = diff(B, mul(S, mul(diff(a, d), diff(a, d))), 1, 10000)
    return diff(mul(A, B), mul(mul(S, S), diff(A, N, 192, 1)), 16, 100000000), H, G


def run(v, s, interval, n=0):
    for mode in range(8 if interval == LOW else len(WEIGHTS)):
        p, h, g = pb(v, s, mode, interval)
        if min(p.values()) >= 0:
            return [1, [], [], mode]
        q = lp(p, [h, g], v, mode)
        if q:
            return q + [mode]
    if n >= 13:
        raise ValueError(v)
    i, j = max(
        E,
        key=lambda e: sum(
            (a / sum(v[e[0]]) - b / sum(v[e[1]])) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return ["edge", i, j, 1, 1] + [
        run(w, s, interval, n + 1) for w in children(v, i, j, 1, 1)
    ]


def verify(v, s, node, interval):
    if node[0] == "edge":
        _, i, j, r, t, l, u = node
        return sum(
            verify(w, s, b, interval) for w, b in zip(children(v, i, j, r, t), (l, u))
        )
    den, q, r, mode = node
    assert mode in range(len(WEIGHTS)) and type(den) == int and den > 0
    p, h, g = pb(v, s, mode, interval)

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


def check(search=False, *, tail=False):
    interval = HIGH if tail else LOW
    name = "diag_tail.json" if tail else "diag_slab.json"
    trees = (
        [run(v, s, interval) for v, s in roots]
        if search
        else json.loads(Path(__file__).with_name(name).read_text())
    )
    n = sum(verify(v, s, b, interval) for (v, s), b in zip(roots, trees, strict=True))
    if not search:
        assert n == (56 if tail else 59)
    print(n, "leaves verified for the diagonal", flush=True)
    if search:
        Path(name).write_bytes(
            (json.dumps(trees, separators=(",", ":")) + "\n").encode()
        )
    return trees


if __name__ == "__main__":
    check("--search" in sys.argv, tail="--tail" in sys.argv)
