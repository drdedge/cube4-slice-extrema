"""Replay the two remaining four-cube slab minimum subdivisions.

The first compares against the equal pair. The second allows a different
comparison on each leaf, namely the equal pair, triple or diagonal.
The linear form l/1000 approximates sqrt(k S) for support size k.
This file checks only polynomial comparisons, not global optimality.
"""

import json
import math
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
import floor_cert
from barrier import E, children, diff, dot, lin, mul, plus, roots


def poly(v, signs, second, k, coeff):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    T = mul(t, t)
    if second:
        h, g = diff(T, S, 10000, 10201), diff(S, T, 121, 100)
    else:
        h, g = diff(T, S, 100000, 68629), diff(S, T, 10201, 10000)
    if k == 4:
        return floor_cert.poly(v, signs, coeff)[0], h, g
    N = {}
    for s in signs:
        f = lin([dot(u, s) for u in v])
        q = mul(f, f)
        N = plus(N, mul(q, q), 1, math.prod(s))
    A = mul(mul(a, b), mul(c, d))
    l = lin([sum(x * y for x, y in zip(coeff, r)) for r in v])
    j = 1000
    if k == 2:
        H = diff(
            mul(l, plus(S, T, 2, 1)), mul(t, plus(S, mul(l, l), 2 * j * j, 1)), j, 1
        )
        H = diff(H, mul(l, mul(c, c)), 100000, j)
        return diff(mul(A, H), mul(mul(l, S), N), 96, 100000 * j), h, g
    H = diff(
        mul(l, mul(S, plus(S, T))),
        mul(mul(t, plus(S, T, 9, 1)), plus(S, mul(l, l), 3 * j * j, 1)),
        18 * j,
        1,
    )
    H = diff(H, mul(mul(l, S), plus(mul(diff(a, c), diff(a, c)), mul(d, d))), 100000, j)
    return diff(mul(A, H), mul(mul(l, mul(S, S)), N), 12, 100000 * j), h, g


def run(v, s, second, index, n=0):
    w = [sum(r[i] / sum(r) for r in v) for i in range(4)]
    choices = (
        [2] if not second else {11: [3, 2], 15: [3], 16: [4, 3]}.get(index, [3, 4, 2])
    )
    for k in choices:
        for mode in [0, 1]:
            coeff = (
                [int(1000 * z * math.sqrt(k / sum(x * x for x in w))) for z in w]
                if mode
                else [1000] * k + [0] * (4 - k)
            )
            p, h, g = poly(v, s, second, k, coeff)
            for i, f in enumerate([h, g]):
                if max(f.values()) < 0:
                    return ["negative", i]
            if min(p.values()) >= 0:
                return [k, 1, [], [], coeff]
            q = floor_cert.lp(p, [h, g], v, mode, k)
            if q:
                return [k, *q, coeff]
    if n >= 30:
        raise ValueError(v)
    i, j = max(
        E,
        key=lambda e: sum(
            (a / sum(v[e[0]]) - b / sum(v[e[1]])) ** 2 for a, b in zip(v[e[0]], v[e[1]])
        ),
    )
    return ["edge", i, j, 1, 1] + [
        run(w, s, second, index, n + 1) for w in children(v, i, j, 1, 1)
    ]


def verify(v, s, second, node):
    if node[0] == "edge":
        _, i, j, r, t, left, right = node
        assert 0 <= i < j < 5 and r > 0 and t > 0
        return sum(
            verify(w, s, second, b)
            for w, b in zip(children(v, i, j, r, t), (left, right), strict=True)
        )
    if node[0] == "negative":
        _, h, g = poly(v, s, second, 2, [1000, 1000, 0, 0])
        assert node[1] in [0, 1] and max((h, g)[node[1]].values()) < 0
        return 1
    k, den, q, r, coeff = node
    assert k in (2, 3, 4) and (second or k == 2)
    assert (
        len(coeff) == 4
        and coeff[0] > 0
        and all(type(c) == int and c >= 0 for c in coeff)
    )
    assert sum(c * c for c in coeff) <= 1000000 * k
    p, h, g = poly(v, s, second, k, coeff)
    assert type(den) == int and den > 0

    def multiplier(u):
        terms = {tuple(key): c for key, c in u}
        assert len(terms) == len(u)
        assert all(
            len(z) == (5 if k == 2 else 7)
            and sorted(z) == list(z)
            and all(0 <= i < 5 for i in z)
            and type(c) == int
            and c > 0
            for z, c in terms.items()
        )
        return terms

    assert (
        min(diff(p, plus(mul(h, multiplier(q)), mul(g, multiplier(r))), den).values())
        >= 0
    )
    return 1


def check(second, search=False):
    name = "floor_mixed.json" if second else "floor_pair.json"
    if search:
        trees = (
            [None]
            + [run(v, s, second, i) for i, (v, s) in enumerate(roots[1:-1], 1)]
            + [None]
        )
    else:
        trees = json.loads(Path(__file__).with_name(name).read_text())
    assert len(trees) == len(roots) == 18 and trees[0] is trees[-1] is None
    n = sum(
        verify(v, s, second, t)
        for (v, s), t in zip(roots[1:-1], trees[1:-1], strict=True)
    )
    print(n, "leaves verified for", name, flush=True)
    if search:
        Path(name).write_bytes(
            (json.dumps(trees, separators=(",", ":")) + "\n").encode()
        )
    return trees


def check_crossings():
    """Isolate the two adjacent crossings by rational enclosures."""
    from fractions import Fraction as F

    def sqrt_bounds(n):
        d = 10**18
        a = math.isqrt(n * d * d)
        return F(a, d), F(a + 1, d)

    a, A = sqrt_bounds(2)
    b, B = sqrt_bounds(3)
    # On each [l,r] bound (P-Q)' and (Q-D)' strictly below by positive numbers.
    for i in range(1010, 1100):
        l, r = F(i, 1000), F(i + 1, 1000)
        assert a - r - 3 * B * (B - l) ** 2 / 8 > 0
        assert 3 * b * (b - r) ** 2 / 8 - (2 - l) ** 3 / 3 > 0

    def gaps(t):
        t = F(t)
        p, P = a * t - t * t / 2, A * t - t * t / 2
        q, Q = 1 - B * (B - t) ** 3 / 8, 1 - b * (b - t) ** 3 / 8
        d = 1 - (2 - t) ** 4 / 12
        return (p - Q, P - q), (q - d, Q - d)

    for i, (l, r) in enumerate(
        [("1.0129201884", "1.0129201885"), ("1.0995249689", "1.0995249690")]
    ):
        assert gaps(l)[i][1] < 0 < gaps(r)[i][0]
        print("Unique adjacent crossing in", l, r)


if __name__ == "__main__":
    check_crossings()
    for mixed in [False, True]:
        check(mixed, sys.argv[1:] == ["--search"])
