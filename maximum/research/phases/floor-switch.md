# Slab minimum transitions

[Switch.phase](SwitchFinal.lean) proves the minimum and equality classes
on (2(√2−1),11/10]. [Switch.slab_minimum](SlabMinimum.lean) includes
the adjacent intervals, all ties and both endpoints.

## Replay

From `maximum`, run `python -IBS research/phases/floor_switch.py`. Keep
assertions enabled. This uses only the Python standard library and the
repository modules. The optional `--search` uses NumPy and SciPy and writes
replacement JSON files to the working directory. Use a scratch directory.
The optimisation only suggests integer multipliers. Replay checks them
from scratch.

Use sorted nonnegative coordinates a ≥ b ≥ c ≥ d and write S for the sum
of their squares. The homogeneous offset is t. In the following table
the intervals refer to t/√S. Set u = 2(√2−1).

| File | Interval | H | G | Leaf comparisons |
| --- | --- | --- | --- | --- |
| `floor_pair.json` | [u,1.01] | 100000t²−68629S | 10201S−10000t² | Pair |
| `floor_mixed.json` | [1.01,1.1] | 10000t²−10201S | 121S−100t² | Pair, triple or diagonal |

The first lower threshold rounds outwards since u² > 0.68629. The pair file contains 83 leaves and the mixed file 108. Both
files use the 18 roots in `barrier.py` in order. Entries 0 and 17 are
null for separate treatment. Internal nodes split an edge as in
`floor_cert.py`. A negative leaf has every coefficient strictly negative
in H or G. A regular leaf records the support size k of the comparator,
a positive denominator m, two nonnegative multipliers Q and R and four
nonnegative integer coefficients defining a linear form l with positive
first coefficient. The squared coefficient norm is at most k·10⁶.
Replay checks every coefficient of mP−HQ−GR is nonnegative. The variables
of these polynomials are the five nonnegative weights on the leaf rays.

Write A = abcd, j = 1000 and N for the signed fourth-power sum from the
active signs. For positive coordinates N = 192A(1−slab). The following
are the three polynomials P.

* For k = 2 put B = jl(2S+t²)−t(2j²S+l²). Use
  P = 96A(100000B−jlc²)−100000jlSN.
* For k = 3 put B = 18jlS(S+t²)−t(9S+t²)(3j²S+l²). Use
  P = 12A(100000B−jlS((a−c)²+d²))−100000jlS²N.
* For k = 4 use the polynomial from [floor_cert.py](floor_cert.py)
  with the mixed interval's H and G. Its strict term uses (a−d)².

## Candidate comparisons

For S = 1 the three candidate slab volumes are

    P₂(t) = √2 t − t²/2
    P₃(t) = 1 − √3 (√3−t)³/8
    P₄(t) = 1 − (2−t)⁴/12.

Use P₄ only for t ≥ 1. In the mixed interval `check_crossings` bounds
the derivatives of P₂−P₃ and P₃−P₄ below by positive rationals on each
of 90 closed intervals of length 0.001. It encloses the radicals by
integer square roots at scale 10¹⁸ and verifies opposite signs at the
following rational endpoints.

| Difference | Unique root in the mixed interval |
| --- | --- |
| P₂−P₃ | (1.0129201884, 1.0129201885) |
| P₃−P₄ | (1.0995249689, 1.0995249690) |

Thus the lower envelope of these three functions follows the equal pair,
then the equal triple, then the diagonal. At each switch only the adjacent
two functions tie for the least value. This comparison alone does not
exclude any other normal.

## From coefficients to the geometric result

Run the full [research checker](../README.md#reproduction) to verify the
Lean proof. The switch option in [emit_floor.py](emit_floor.py) builds
both partitions. [SwitchCheck](SwitchCheck.lean) permits only the pair
in the first partition. In the second, each regular leaf selects one
of the three candidates. [SwitchBound](SwitchBound.lean) bounds the
volume below by the minimum of the applicable corrected expressions

    P₂(t) + c²/200000
    P₃(t) + ((a−c)²+d²)/1600000
    P₄(t) + (a−d)²/1200000.

The minimum remains continuous in the coordinates at fixed t.
[SwitchLimit](SwitchLimit.lean) raises zero coordinates and renormalises,
so these corrections survive passage to d = 0. For c > 0 the pair
comparison is strict. A zero triple correction forces a = b = c and
d = 0, and a zero diagonal correction forces all magnitudes equal.

[SwitchLower](SwitchLower.lean) treats full slabs and the axial plateau.
[SwitchPair](SwitchPair.lean) deals separately with c = 0, where the first
correction vanishes even on unequal pairs. [SwitchCross](SwitchCross.lean)
isolates both roots and proves the comparisons. The proof of
[triple attainment](SwitchCandidates.lean) integrates the remaining
cap from t to √3. The earlier first-slab theorem supplies the axis tie
at the lower endpoint.
