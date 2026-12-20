# Five-dimensional comparison experiment

The offset convention is x.y = t/2 on the centred unit cube. For a
positive integer direction v of length r, let H(s) = max(s.v - tr, 0)
for signs s. Inclusion-exclusion for the sum of independent uniform
coordinates gives a two-sided tail of

    sum_s prod(s) H(s)^n / (2^(n-1) n! prod(v)).

Subtract this from one for slab volume. Differentiation gives section
volume with exponent and factorial reduced by one and an extra factor r.
Zero coefficients integrate out with unit weight.

## Exact finite comparison

Run `python -IBS probe.py --exact` using Python 3. At t = 27/100 this
encloses each signed power by bounding r between consecutive multiples of
10^-24 with integer square root. Comparisons use fractions before display.

All 42,484 sorted non-diagonal 5-tuples with integer entries from 1 to 20
gave both volumes strictly above the axis and strictly below the full
diagonal. Proportional tuples count separately. The largest upper bounds
came from (19,20,20,20,20) in both tests.

For the section, the bracket in ../../analysis/Peak.lean bounds the 4D
branch value above by 1.207789402 (rounded upwards). Every 5D unit normal
with a zero coefficient reduces to a 4D section. In contrast, the rational
unit normal (5,6,6,6,6)/13 gives exactly 5603166380357/4608000000000.
It beats all such lower-dimensional sections, but the 5D diagonal gives
about 1.21660243609, higher still. Thus any global section maximiser in
5D at this offset must have full support. This calculation uses the
general inclusion-exclusion formula and the 4D theorem. The [Lean supplement](../Extensions.md) now checks
the full finite grid and derives the five-dimensional formulae. The
floating-point screen below remains exploratory.

## Floating-point screen

Run `python probe.py` with NumPy (tested with NumPy 2.5.5).
For each t from 0.001 to 2.236 in steps of 0.001, the reference envelope
uses the axis, the full diagonal, and directions on 2, 3 or 4 coordinates
with k entries equal to 1 and all remaining nonzero entries equal to u.
Here 1 <= k < support size and u ranges from 0.05 to 1 in steps of 0.005.
The candidate set comprises all four 5D multiplicities at the same ratios
excluding u = 1, and 2,048 normalised random rays (seed 2700).

For each of sections and slabs, 6,278,688 comparisons yielded no value
outside this envelope by more than 10^-8. This is a numerical search with
a sampled benchmark. Rounding, unsampled ratios, offsets and directions,
especially near zero coordinates, remain limitations. No global 5D
optimum or published conjecture is established by this search.
