"""Search both 4D slab envelopes. Run python search.py with NumPy and SciPy."""
import itertools
import math
from fractions import Fraction as F
from collections import Counter

import numpy as np
from scipy.optimize import brentq, minimize
from scipy.stats import qmc

SIGNS = {k: list(itertools.product([1, -1], repeat=k)) for k in range(1, 5)}
S2, S3 = math.sqrt(2), math.sqrt(3)


def diagonal(t):
    return t*(16 - 8*t*t + 3*t**3)/12


def pair(t):
    return S2*t - t*t/2


def triple(t):
    return 1 + S3*(t-S3)**3/8


def tail(t):
    return 1 - (2-t)**4/12


T = [0, brentq(lambda t: pair(t)-diagonal(t), .2, .3), 2*(S2-1),
     brentq(lambda t: diagonal(t)-(1+t*t)/2, .82, .84), 1,
     brentq(lambda t: pair(t)-triple(t), 1, 1.03),
     brentq(lambda t: triple(t)-tail(t), 1.05, 1.2), 2]


def bounds(t):
    lo = np.select([t < T[2], t < T[5], t < T[6]], [t, pair(t), triple(t)], tail(t))
    hi = np.select([t < T[1], t < T[3], t < 1], [pair(t), diagonal(t), (1+t*t)/2], 1.)
    return lo, hi


def volume(x, t):
    # Twice the upper tail of a sum of independent uniform variables,
    # reflected at each of the 2^k corners by inclusion-exclusion.
    a = x / np.linalg.norm(x, axis=-1, keepdims=True)
    k = a.shape[-1]
    terms = 0
    for sign in SIGNS[k]:
        w = sum(c*a[..., i] for i, c in enumerate(sign))
        terms += math.prod(sign)*np.maximum(w-t, 0)**k
    return 1 - terms/(2**(k-1)*math.factorial(k)*a.prod(axis=-1))


def sqrt_bounds(x):
    scale = 10**60
    n = math.isqrt(x.numerator*scale**2 // x.denominator)
    return F(n, scale), F(n+1, scale)


def margins_exact(x, t):
    # A rational direction w normalised by sqrt(w.w). Enclose each radical
    # by exact rational endpoints. Compare against all viable candidates,
    # avoiding decisions about rounded branch transition points.
    w = [F(float(v)) for v in x if v > 0]
    t = F(float(t))
    k = len(w)
    r, R = sqrt_bounds(sum(v*v for v in w))
    den = 2**(k-1)*math.factorial(k)*math.prod(w)
    lo = hi = F(1)
    for s in SIGNS[k]:
        h = sum(c*v for c, v in zip(s, w))
        u, v = (max(0, h-t*b)**k/den for b in (R, r))
        if math.prod(s) == 1:
            lo -= v
            hi -= u
        else:
            lo += u
            hi += v
    a, A = sqrt_bounds(F(2))
    b, B = sqrt_bounds(F(3))
    candidates = [(min(t, 1),)*2,
                  (a*t-t*t/2, A*t-t*t/2) if t*t <= 2 else (1, 1),
                  (1-B*(B-t)**3/8, 1-b*(b-t)**3/8) if t*t <= 3 else (1, 1),
                  ((diagonal(t) if t <= 1 else tail(t)),)*2]
    if F(1, 2) <= t*t <= 1:
        candidates.append(((1+t*t)/2,)*2)
    lower = min(u for u, v in candidates)
    upper = max(v for u, v in candidates)
    max_lower = min(v for u, v in candidates)
    upper_min = max(u for u, v in candidates)
    # Returning two intervals distinguishes cancellation from unresolved cases.
    return ((lo-max_lower, hi-lower), (upper_min-hi, upper-lo))


def main():
    # Controls at an axis lower extremum and a diagonal upper extremum.
    # A 10^-12 inward shift of either bound must be detected.
    eps = F(1, 10**12)
    for x, side in [([1], 0), ([1]*4, 1)]:
        a, b = margins_exact(x, .27)[side]
        assert -eps < a <= 0 <= b < eps
        assert b-eps < 0
    assert abs(volume(np.ones(4), .27) - .3482066025) < 1e-14
    assert abs(volume(np.array([3.,4.]), .27) - (1-(1.4-.27)**2/1.92)) < 1e-14
    print("transitions", T, flush=True)
    rng = np.random.default_rng(20261220)
    counts = Counter()

    def check(x, t, name):
        lo, hi = bounds(t)
        v = volume(x, t)
        counts[name] += len(t)
        for i in np.flatnonzero(np.maximum(lo-v, v-hi) > 1e-10):
            counts["rechecked"] += 1
            ms = margins_exact(x[i], t[i])
            if any(b < 0 for a, b in ms):
                counts["certified"] += 1
                print("CERTIFIED", list(map(float, x[i])), float(t[i]), ms, flush=True)
            elif any(a < 0 for a, b in ms):
                counts["ambiguous"] += 1
            else:
                counts["roundoff"] += 1
                if counts["roundoff"] <= 3:
                    print("roundoff", list(map(float, x[i])), float(t[i]),
                          "float gap", float(min(v[i]-lo[i], hi[i]-v[i])),
                          "rigorous gap >=", float(min(a for a, b in ms)))
        return np.stack([v-lo, hi-v])

    offsets = sorted({v+d for v in T for d in [-1e-4,-1e-6,0,1e-6,1e-4]
                      if 0 <= v+d <= 2} | set(np.linspace(0, 2, 201)))
    for k in range(1, 5):
        for j in range(7):
            u = qmc.Sobol(k, seed=100*k+j).random_base2(16)
            x = np.column_stack((np.ones(len(u)), .002+.998*u[:, 1:]))
            t = T[j]+(T[j+1]-T[j])*u[:, 0]
            check(x, t, "Sobol")
        if k == 1:
            continue
        # Explicit sign walls and their immediate neighbours.
        x = np.column_stack((np.ones(4096), rng.uniform(.01, 1, (4096,k-1))))
        for sign in SIGNS[k][2**(k-1):]:
            w = abs(x @ np.array(sign))/np.linalg.norm(x, axis=1)
            for delta in (-1e-7, 0, 1e-7):
                check(x, np.clip(w+delta, 0, 2), "wall")
        for t in offsets:
            # Repeated coordinates, including all two-block families.
            r = np.linspace(.002, 1, 1024)
            x = np.concatenate([np.column_stack((np.ones((len(r), j)),
                                np.tile(r[:, None], (1,k-j)))) for j in range(1,k)])
            check(x, np.full(len(x), t), "two-block")
        for t in T[1:-1] + list(np.linspace(.025, 1.975, 40)):
            x = np.column_stack((np.ones(512), rng.uniform(.002, 1, (512,k-1))))
            margins = check(x, np.full(len(x), t), "starts")
            for side, b in enumerate(bounds(t)):
                def obj(y):
                    return (1-2*side)*(volume(np.r_[1., y], t)-b)
                for i in np.argsort(margins[side])[:3]:
                    res = minimize(obj, x[i, 1:], method="L-BFGS-B",
                                   bounds=[(.002, 1)]*(k-1))
                    counts["local_evals"] += res.nfev
                    check(np.r_[1., res.x][None, :], np.array([t]), "local_results")
        print(k, counts, flush=True)


if __name__ == "__main__":
    main()
