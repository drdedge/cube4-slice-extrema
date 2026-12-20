"""Exact angular-derivative test for the 14 open four-cube chambers."""

from itertools import combinations, product
from collections import Counter
from math import prod
from pathlib import Path
import sys

here = Path(__file__).resolve()
sys.path[:0] = [str(here.parents[3]), str(here.parents[1] / 'minimum')]
from mincones import diff, dot, lin, mul, roots
from verify_formulas import CHAMBERS


def angular_test(rays, signs, degree):
    """Find a pair of coordinates with strictly signed angular derivative."""
    x = [lin(col) for col in zip(*rays)]
    n = len(next(iter(signs)))
    numer, grad = {}, [{} for _ in range(n)]
    for s in signs:
        f = lin(dot(v, s) for v in rays)
        power = {(): 1}
        for _ in range(degree - 1):
            power = mul(power, f)
        numer = diff(numer, mul(power, f), 1, -prod(s))
        for i, sign in enumerate(s):
            grad[i] = diff(grad[i], power, 1, -degree * sign * prod(s))
    terms = [diff(mul(x[i], grad[i]), numer) for i in range(n)]
    for i, j in combinations(range(n), 2):
        d = diff(mul(mul(x[j], x[j]), terms[i]), mul(mul(x[i], x[i]), terms[j]))
        lo, hi = min(d.values()), max(d.values())
        if lo >= 0 and hi > 0:
            return f'+{i+1}{j+1}'
        if lo < 0 and hi <= 0:
            return f'-{i+1}{j+1}'
    return '?'


def strata():
    """Group relatively open cone faces by support, ties and sweep signs."""
    groups = {}
    for vs, _ in roots:
        for size in range(1, 6):
            for face in combinations(vs, size):
                u = tuple(map(sum, zip(*face)))
                n = sum(x > 0 for x in u[:4])
                if n < 2 or not 0 < u[4] < sum(u[:4]):
                    continue
                ties = tuple(u[i] == u[i+1] for i in range(n-1))
                signs = tuple(product((1, -1), repeat=n))
                active = tuple(s for s in signs if dot(u, s) > 0)
                walls = tuple(s for s in signs if dot(u, s) == 0)
                groups.setdefault((active, ties, walls), set()).update(face)
    return groups


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--unresolved']):
        raise SystemExit("usage: angular.py [--unresolved]")
    # All roots of the same sign pattern belong to one convex cone.
    cones = {}
    for rays, signs in roots:
        if signs:
            cones.setdefault(frozenset(signs), set()).update(rays)
    if set(cones) != set(CHAMBERS.values()):
        raise ArithmeticError('Sign chambers disagree with the indexing table')
    print('Chamber  Section  Slab complement')
    for k, signs in sorted(CHAMBERS.items()):
        rays = sorted(cones[signs])
        print(f'{k:7}', *(f'{angular_test(rays, signs, q):>8}' for q in (3, 4)))
    counts = Counter()
    for (active, ties, walls), rays in strata().items():
        n = len(active[0])
        for q in (n-1, n):
            # At a moving two-coordinate wall the section need not be smooth.
            if q == 1 and walls:
                outcome = 'kink'
            else:
                outcome = 'open' if angular_test(sorted(rays), active, q) == '?' else 'excluded'
            counts[n, q, outcome] += 1
            if sys.argv[1:] and outcome != 'excluded':
                print(outcome, f'n={n} q={q}', 'ties', ties, 'positive', active, 'walls', walls)
    print('Support  Degree  Excluded  Open  Kink')
    for n in range(2, 5):
        for q in (n-1, n):
            print(f'{n:7} {q:7}', *(f'{counts[n,q,r]:6}' for r in ('excluded','open','kink')))
