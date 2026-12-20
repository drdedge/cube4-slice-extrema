"""Exact power-sum moments for sections and slabs at rational unnormalised heights."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def moment(ray, height, order, *, slab=False):
    """Return section moment divided by ||ray||, or the slab moment.

    The section is ray · x = height. For slabs use |ray · x| ≤ height.
    Zero coordinates contribute their full unit-interval moments.
    """
    ray = tuple(ray)
    if not isinstance(height, (int, F)) or not all(isinstance(x, (int, F)) for x in ray):
        raise TypeError("use integers or Fraction for exact inputs")
    if order not in (2, 4) or height < 0 or not any(ray):
        raise ValueError("expected order 2 or 4, nonnegative height and a nonzero ray")
    v = [abs(a) for a in ray if a]
    n = len(v)
    if n < 2:
        raise ValueError("the one-coordinate case is a box")
    degree = n if slab else n - 1
    free = F(len(ray) - n, 2**order * (order + 1))
    value = F(0)
    for signs in product((-1, 1), repeat=n):
        h = max(F(sum(a*s for a, s in zip(v, signs)), 2) - height, F(0))
        # Translate upper-bound violations. Each coordinate then has the
        # form s/2 - u/a on the nonnegative simplex of total mass h.
        coeff = free * h**degree / factorial(degree)
        for k in range(order + 1):
            powers = sum(F(s, 2)**(order-k) * F(-1, a)**k for a, s in zip(v, signs))
            coeff += comb(order, k) * factorial(k) * powers * h**(degree+k) / factorial(degree+k)
        value += prod(signs) * coeff
    value /= prod(v)
    return F(len(ray), 2**order * (order + 1)) - 2*value if slab else value


if __name__ == "__main__":
    for m, expected in [(2, F(37, 12960)), (4, F(493, 544320))]:
        pair = moment((3, 2, 0, 0), F(1, 2), m)
        full = moment((2, 2, 2, 1), F(1, 2), m)
        if pair - full != expected:
            raise ArithmeticError("moment gap disagrees with direct integration")
        print(f"Order {m}, gap divided by sqrt(13) = {expected}")
