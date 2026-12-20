"""Search 5D sections and slabs at offset t/2. Run python probe.py.

The float screen needs NumPy. python -IBS probe.py --exact uses only Python.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import factorial, isqrt, prod
import sys


def bounds(v, slab):
    """Rational enclosure at t = 27/100, v an unnormalised positive integer ray."""
    n = len(v)
    q = n - 1 + slab
    scale = 10**24
    r = isqrt(sum(a*a for a in v)*scale**2)
    den = 100*scale
    lower = upper = 0
    # For signed terms evaluate both monotone endpoints before summing.
    for signs in product((-1, 1), repeat=n):
        h = den*sum(x*y for x, y in zip(v, signs)) - 27*r
        lo = max(h-27, 0)**q
        hi = max(h, 0)**q
        if prod(signs) == 1:
            lower += lo
            upper += hi
        else:
            lower -= hi
            upper -= lo
    divisor = den**q * 2**(n-1) * factorial(q) * prod(v)
    if slab:
        return 1-F(upper, divisor), 1-F(lower, divisor)
    return (F(min(r*lower, (r+1)*lower), divisor*scale),
            F(max(r*upper, (r+1)*upper), divisor*scale))


def exact_grid():
    """Compare every sorted non-diagonal integer 5-tuple to the diagonal and axis."""
    diagonal = (1,)*5
    targets = [bounds(diagonal, slab) for slab in (False, True)]
    runner_up = [(F(0), ())]*2
    count = 0
    for v in combinations_with_replacement(range(1, 21), 5):
        if v[0] == v[-1]:
            continue
        count += 1
        for slab in (False, True):
            lo, hi = bounds(v, slab)
            if not (F(27,100) if slab else 1) < lo <= hi < targets[slab][0]:
                raise ArithmeticError((v, slab, lo, hi))
            runner_up[slab] = max(runner_up[slab], (hi, v))
    print('Exact non-diagonal integer tuples, each objective:', count)
    for name, (lo, hi), (bound, v) in zip(('section', 'slab'), targets, runner_up):
        print(name, 'diagonal lower', float(lo), 'max upper on grid', float(bound), v)

    # Bound the verified 4D branch at its isolated root (Peak.lean).
    u, v = F(53567753, 10**8), F(53567754, 10**8)
    def root_floor(x):
        y = (3+x*x)*10**40
        return F(isqrt(y.numerator//y.denominator), 10**20)
    a, b = root_floor(u), root_floor(v)+F(1, 10**20)
    s, t = F(27,100)*a, F(27,100)*b
    numerator = (3+v-s)**3-(3-v-t)**3-3*(1+u-t)**3
    upper = b*numerator/(48*u)
    if not 0 < upper < F(120779, 100000) < F(12166, 10000) < targets[0][0]:
        raise ArithmeticError('4D comparison failed')
    print('4D branch upper', float(upper), 'below 5D diagonal')
    # 5^2 + 4*6^2 = 13^2. No irrational normalisation in this example.
    v5 = (5, 6, 6, 6, 6)
    raw = sum(prod(s)*max(100*sum(x*y for x,y in zip(v5,s))-27*13, 0)**4
              for s in product((-1,1), repeat=5))
    witness = F(13*raw, 100**4*16*24*prod(v5))
    if not upper < witness < targets[0][0]:
        raise ArithmeticError('rational witness comparison failed')
    print('5D (5,6,6,6,6)/13 section', witness)


def screen():
    import numpy as np
    rng = np.random.default_rng(2700)
    t = np.arange(1, 2237)/1000
    candidates = rng.uniform(.05, 1., size=(2048, 5))
    candidates /= candidates.max(axis=1, keepdims=True)
    for slab in (False, True):
        low = np.minimum(t, 1) if slab else (t <= 1).astype(float)
        high = low.copy()
        def evaluate(v):
            n = v.shape[1]
            q = n-1+slab
            rays = v/np.linalg.norm(v, axis=1, keepdims=True)
            score = np.zeros((len(v), len(t)))
            for signs in product((-1, 1), repeat=n):
                heights = (rays @ signs)[:, None]
                score += prod(signs)*np.maximum(heights-t, 0)**q
            score /= 2**(n-1)*factorial(q)*np.prod(rays, axis=1)[:, None]
            return 1-score if slab else score

        def family(n,k):
            ratios = np.arange(10, 201)/200
            return np.column_stack([np.ones_like(ratios)]*k+[ratios]*(n-k))

        for n in range(2,5):
            for k in range(1,n):
                f = evaluate(family(n,k))
                low = np.minimum(low,f.min(axis=0))
                high = np.maximum(high,f.max(axis=0))
        diag = evaluate(np.ones((1,5)))[0]
        low = np.minimum(low,diag)
        high = np.maximum(high,diag)
        count = hits = 0
        for rays in [family(5,k)[:-1] for k in range(1,5)] + list(np.split(candidates,16)):
            f = evaluate(rays)
            delta = np.maximum(f-high,low-f)
            count += delta.size
            hits += np.count_nonzero(delta > 1e-8)
            if delta.max() > 1e-8:
                i,j = np.unravel_index(delta.argmax(),delta.shape)
                print('Candidate only:', rays[i],t[j],f[i,j],low[j],high[j])
        print('slab' if slab else 'section',count,'float tests, hits >1e-8:',hits)


if __name__ == '__main__':
    if sys.argv[1:] == ['--exact']:
        exact_grid()
    elif not sys.argv[1:]:
        screen()
    else:
        raise SystemExit('usage: python probe.py [--exact]')
