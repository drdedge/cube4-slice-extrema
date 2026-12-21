"""Exact integer replay for the two slab maximum transitions.

Band 0 covers the equal pair switch. Bands 1 and 2 share a boundary at
10^6 t² = 687091 S. Each leaf either excludes an offset, compares the
slab to a pair or diagonal, or uses the quadratic below the diagonal.
"""

import json
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / "barrier")]
import diag_slab
import emit_low
import high_cert
from barrier import children, diff, lin, mul, plus, roots

BANDS = ("Early", "Mid", "Late")


def polynomials(v, signs, band, mode):
    a, b, c, d, t = map(lin, zip(*v))
    S = plus(plus(mul(a, a), mul(b, b)), plus(mul(c, c), mul(d, d)))
    T = mul(t, t)
    lo, hi = ((289, 529), (6724, 687091), (687091, 9025))[band]
    H = diff(T, S, 1000000 if band == 2 else 10000, lo)
    G = diff(S, T, hi, 1000000 if band == 1 else 10000)
    if mode >= 0:
        assert mode < len(diag_slab.WEIGHTS)
        A, B = ((1970, 46715), (10882, 0), (10400, 0))[band]
        P = diag_slab.pb(v, signs, mode, (0, 0, A, B))[0]
    elif band == 0:
        assert mode == -1
        P = mul(emit_low.polynomial(v, signs, True), plus(a, b))
    else:
        prod = mul(mul(a, b), mul(c, d))
        P = plus(high_cert.polys(v, signs)[0], mul(prod, mul(c, c)), 100, 99)
        if mode == -2:
            assert band == 1
            P = plus(P, mul(prod, diff(S, T, 192 * 120927, 192 * 176000)), 10000)
        else:
            assert mode == -1
    return P, H, G


def terms(poly, positive=True):
    result = {tuple(key): x for key, x in poly}
    assert len(result) == len(poly)
    for key, x in result.items():
        assert type(x) is int and (not positive or x >= 0)
        assert tuple(sorted(key)) == key and all(
            type(i) is int and 0 <= i < 5 for i in key
        )
    return result


def verify(v, s, node, band):
    if node[0] == "edge":
        _, i, j, p, q, l, r = node
        assert 0 <= i < j < 5 and p > 0 and q > 0
        return sum(
            verify(w, s, child, band)
            for w, child in zip(children(v, i, j, p, q), (l, r), strict=True)
        )
    if node[0] == "negative":
        _, i = node
        assert i in (0, 1) and max(polynomials(v, s, band, -1)[1 + i].values()) < 0
        return 1
    k, q, r, mode = node[:4]
    assert type(k) is int and k > 0 and type(mode) is int and len(node) in (4, 5)
    P, H, G = polynomials(v, s, band, mode)
    residual = diff(P, plus(mul(H, terms(q)), mul(G, terms(r))), k)
    if len(node) == 5:
        for weight, square in node[4]:
            f = terms(square, False)
            residual = diff(residual, mul(terms(weight), mul(f, f)))
    assert min(residual.values()) >= 0
    return 1


def check(band):
    path = Path(__file__).with_name("envelope_" + BANDS[band].lower() + ".json")
    trees = json.loads(path.read_text())
    assert [i for i, tree in enumerate(trees) if tree is None] == ([11] if band else [])
    n = sum(
        verify(v, s, tree, band)
        for (v, s), tree in zip(roots, trees, strict=True)
        if tree is not None
    )
    assert n == (41, 82, 391)[band]
    print(n, "leaves verified for", path.name, flush=True)
    return trees


if __name__ == "__main__":
    for index in range(len(BANDS)):
        check(index)
