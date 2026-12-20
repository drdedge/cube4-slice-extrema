# Remaining slab minimum comparisons

These are exact polynomial checks in Python. The two subdivisions have
no Lean assembly yet. In particular this note does not extend the proven
intervals in [the phase table](../programme/A.md).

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

## Outstanding Lean obligations

1. Check the two partitions with the existing subdivision and slab wall
   lemmas. Every regular leaf must supply its own comparison. Taking the
   minimum of the candidate values permits different comparisons on
   adjacent leaves. Cover root 0 with `slab_plateau` and root 17 with
   `slab_full`. On the plateau t/a ≥ t ≥ P₂(t) for t ≥ u, with equality
   requiring the axis at u.
2. For S = 1 use (l−j√k)² ≥ 0 to upper-bound B in the pair and triple
   tests. Divide by the positive factors to bound the slab below by
   the corresponding candidate plus a strict remainder. For k = 4 extend
   the lower endpoint of `floor_bound` from 1.1 to 1.01. Recheck the
   auxiliary cubic and bracket there.
3. Retain the remainders before taking limits. For d = 0 and c > 0,
   use continuity of the graph integral in d. Perturb into the interior
   of the selected offset interval at its endpoints. Either work with
   the common minimum of the corrected bounds or extract a subsequence
   using the same comparator. For c = 0 use the exact pair envelope
   below 1 and the chamber formula or full support criterion at and
   above 1. The pair remainder alone does not force a = b.
4. Prove the candidate formulas, attainment and the two crossing
   isolations in Lean. The predicted equality sets up to signed
   permutations are the equal pair on the first interval, joined by
   the axis at u, then the three successive families and adjacent ties
   described above. Exclude all other orbits using the strict terms and
   the support analysis.
