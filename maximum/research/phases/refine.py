"""Refine angular.py's residual strata. Requires SymPy, SciPy and NumPy.

Numerical searches suggest multipliers and boxes only. All coefficient
tests use integers, including the Poincaré–Miranda checks. A stationary
direction need not be an extremum. Run with --details for individual
strata, generating rays and reduced angular equations.
"""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm, prod
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import least_squares, linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "programme"))
from angular import angular_test, strata


def separates(polys, y):
    """Combine the equations after multiplying by monomials of degree ≤ 2."""
    for degree in range(min(p.total_degree() for p in polys), 8):
        columns = []
        for p in polys:
            extra = degree - p.total_degree()
            if not 0 <= extra <= 2:
                continue
            for mon in combinations_with_replacement(range(len(y)), extra):
                columns.append(
                    {
                        tuple(e + mon.count(i) for i, e in enumerate(k)): int(c)
                        for k, c in p.terms()
                    }
                )
        if not columns:
            continue
        rows = [[c.get(k, 0) for c in columns] for k in sorted(set().union(*columns))]
        a = np.array(rows, dtype=float)
        result = linprog(
            -a.sum(axis=0), A_ub=-a, b_ub=np.zeros(len(rows)), bounds=(-1, 1)
        )
        if result.success and result.fun < -1e-6:
            f = [Fraction(float(x)).limit_denominator(100000) for x in result.x]
            scale = lcm(*(x.denominator for x in f))
            u = [int(x * scale) for x in f]
            v = [sum(i * j for i, j in zip(u, row)) for row in rows]
            if min(v) >= 0 and max(v) > 0:
                return True
    return False


def crosses(p):
    """Opposite signs at two strictly positive ray combinations imply a root."""
    n = len(p.gens)
    signs = set()
    for point in product((1, 2, 10, 100, 10000), repeat=n):
        if min(point) != 1:
            continue
        signs.add(sp.sign(p(*point)))
        if 0 in signs or len(signs) > 1:
            return True
    return False


def miranda(polys):
    """Seek a transverse root, certified by integer Taylor coefficients.

    Freeze all but k ray weights for k equations. In the box c ± R, the
    adjugate of the centre Jacobian sends the linear term to det(J) times
    the displacement. Strict domination on each opposite pair of faces
    suffices by Poincaré–Miranda. No numerical tolerance enters the proof.
    """
    y = polys[0].gens
    k = len(polys)
    f = sp.Matrix([p.as_expr() for p in polys])
    jac = f.jacobian(y)
    value = sp.lambdify([y], f, "numpy", cse=True)
    deriv = sp.lambdify([y], jac, "numpy", cse=True)
    rng = np.random.default_rng(0)
    for _ in range(200):
        v = np.exp(rng.uniform(-2, 2, len(y)))
        indices = rng.permutation(len(y))[:k]

        def fun(z, v=v, indices=indices):
            v[indices] = z
            return value(v).ravel()

        def derivative(z, v=v, indices=indices):
            v[indices] = z
            return deriv(v)[:, indices]

        trial = least_squares(
            fun,
            v[indices],
            jac=derivative,
            bounds=(0.001, 500),
            max_nfev=100,
            gtol=1e-13,
            xtol=1e-14,
            ftol=1e-14,
        )
        if np.linalg.norm(fun(trial.x)) > 1e-6:
            continue
        centre = list(map(int, np.round(10**10 * v)))
        radius = 10000
        if min(centre) <= radius:
            continue
        j = jac[:, list(indices)].xreplace(dict(zip(y, centre)))
        det = j.det()
        if not det:
            continue
        axes = [y[i] for i in indices]
        shift = {u: c + (u if u in axes else 0) for u, c in zip(y, centre)}
        error = j.adjugate() * f.xreplace(shift) - det * sp.Matrix(axes)

        def bound(p, radius=radius, axes=axes):
            return sum(abs(c) * radius ** sum(e) for e, c in sp.Poly(p, *axes).terms())

        if all(bound(p) < abs(det) * radius for p in error):
            return True
    return False


def analyse(active, ties, q, rays, *, split=True):
    n = len(ties) + 1
    x = sp.symbols("a b c d")[:n]
    t = sp.Symbol("t")
    f = sum(prod(s) * (sum(i * j for i, j in zip(s, x)) - t) ** q for s in active)
    grad = [a * f.diff(a) - f for a in x]
    # Substitute all ray constraints only after differentiating, including at ties.
    y = sp.symbols("y:" + str(len(rays)))
    forms = [sum(c * v for c, v in zip(y, col)) for col in zip(*rays)]
    coords = dict(zip(x + (t,), forms[:n] + forms[-1:]))
    eq = []
    stars = [[] for _ in x]
    for i, j in combinations(range(n), 2):
        d = x[j] ** 2 * grad[i] - x[i] ** 2 * grad[j]
        p = sp.Poly(d.xreplace(coords), *y)
        if p.is_zero:
            continue
        # Strip multiplicities and factors strictly signed on the positive orthant.
        factors = [
            h for h, _ in p.factor_list()[1] if min(h.coeffs()) < 0 < max(h.coeffs())
        ]
        if not factors:
            return "excluded", []
        reduced = prod(factors)
        for centre in (i, j):
            if reduced not in stars[centre]:
                stars[centre].append(reduced)
        if reduced not in eq:
            eq.append(reduced)
    if not eq:
        return "stationary", []
    if split and len(eq) == 1 and crosses(eq[0]):
        return "crossing", eq
    if len(eq) > 1 and separates(eq, y):
        return "excluded", []
    if not split:
        return "open", eq
    # A common zero of all angular derivatives involving one fixed
    # coordinate forces all remaining derivatives to vanish by transitivity.
    shortest = min(stars, key=lambda e: (len(e), sum(p.total_degree() for p in e)))
    for star in (stars[0], shortest):
        if star and miranda(star):
            return "miranda", eq
    for index in (0, 3):
        parts = cut(rays, index)
        if parts and all(
            analyse(active, ties, q, part, split=False)[0] == "excluded"
            for part in parts
        ):
            return "split", eq
    return "open", eq


def cut(rays, index):
    """Split at x_i = t. Test both open halves and their common wall.

    Balance opposite signs by positive combinations of each pair. Every
    point represented with strictly positive weights still admits strictly
    positive weights on the indicated list (distribute the smaller signed
    mass proportionally over the larger one).
    """
    pos = [(r, r[index] - r[4]) for r in rays if r[index] > r[4]]
    neg = [(r, r[4] - r[index]) for r in rays if r[index] < r[4]]
    if not pos or not neg:
        return []
    wall = [r for r in rays if r[index] == r[4]]
    for u, a in pos:
        for v, b in neg:
            wall.append(tuple(a * j + b * i for i, j in zip(u, v)))
    return [wall, wall + [u for u, _ in pos], wall + [v for v, _ in neg]]


def main():
    if sys.argv[1:] not in ([], ["--details"]):
        raise SystemExit("usage: refine.py [--details]")
    counts = Counter()
    for (active, ties, walls), r in strata().items():
        n = len(ties) + 1
        rays = sorted(r)
        for q in (n - 1, n):
            eq = []
            if q == 1 and walls:
                result = "kink"
            elif angular_test(rays, active, q) != "?":
                continue
            elif all(ties):
                result = "equal"
            else:
                result, eq = analyse(active, ties, q, rays)
            counts[n, q, result] += 1
            if sys.argv[1:]:
                print(
                    result, n, q, ties, active, walls, rays, [p.as_expr() for p in eq]
                )
    for n in range(2, 5):
        for q in (n - 1, n):
            print(n, q, {r: k for (i, j, r), k in counts.items() if (i, j) == (n, q)})


if __name__ == "__main__":
    main()
