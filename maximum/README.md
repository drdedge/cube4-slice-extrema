# A fixed-offset maximum for four-dimensional cube slices

[The global theorem](analysis/Global.lean) proves the maximum and
uniqueness up to signed permutations at t = 27/100 for a·x = t/2
in the centred unit cube, with a unit normal. See the
[checkpoint](CHECKPOINT.md) for the exact statement, geometric definition
and reproduction instructions.

See the [variable-offset proofs](research/README.md) for the complete
missing maximum branch, the first minimum interval and the Hausdorff
measure identification.

## Formal coverage

| File | What Lean checks |
| --- | --- |
| Maximum.lean | Algebraic identities, coordinate bound, exact rational brackets and witness comparison |
| Symmetry.lean | An ordered local maximum of the Chamber 14 formula above the threshold has three equal largest coordinates, under the stated chamber inequality |
| Roots.lean | Assuming roots on either side of 3/4, there are no others in (0,1). The polynomial and the derivative factor have the same sign |
| Subdivision.lean | Positive weighted edge splits cover their parent. Four-linear forms extend the ray tests to the cone. An accepted tree gives the claimed bound under the diagonal and linearity hypotheses |
| Quartic.lean and Signs.lean | The actual quartic satisfies those hypotheses, and checked wall signs recover the positive-part sum |
| Transfer.lean | Lifting rational generators to an ordered field preserves wall tests and zero-multiplier lower leaves |
| ConeTest.lean | One Chamber 13 cone including all 16 signs, with the target inequality valid over the full ordered field |
| CheckerTest.lean | A valid split is accepted. Omitting the split or changing its weight fails |
| Unordered.lean | Reduction from 625 ordered to 70 unordered quadruples via adjacent swaps |
| Integer.lean | Soundness of the integer leaf test with a general quadratic multiplier, including strict exclusion when the scale is zero |
| Split, Start, Walls and generated Partition | All compact branches, signs, sorted coverage and exceptional faces |
| Boundary, Chamber and LocalSort | Separation at zero and the local polynomial cap under reordering |
| analysis/RealBranch.lean | Real existence, uniqueness in each bracket and signs on (0,1), using Mathlib separately |

The Mathlib modules in [analysis](analysis/) connect this to the
calculus, compactness, volume integral and signed permutation action.
The symmetry theorem uses a local bound on the polynomial formula on a
spherical neighbourhood. The original executable replay remains a separate
cross-check using a different subdivision.

## Reproduction

With Lean 4.36.0 available through elan and Python on the path, run in PowerShell:

    ./check.ps1 -KernelCover

To check the global theorem, follow the [Mathlib step](CHECKPOINT.md)
using the build directory printed by the command.

Omit the switch for the faster run, which checks the compact cover in Python
and still builds the Lean soundness proofs and runs the original replay.

The script builds in a fresh temporary directory to keep build products
outside the release tree. For manual checks, copy this directory outside
the release tree and run:

    lake build Proofs replay
    lake env lean Tamper.lean
    .lake/build/bin/replay.exe
    .lake/build/bin/replay.exe --tamper
    python -IBS crosscheck.py

Tamper.lean must fail twice with false propositions (exit 1).
Normal replay must report 2535 cones, 61823 nodes, depth 28 (exit 0).
The lowered bound 1.20770 must give an unresolved subdivision (exit 1).
Unknown or extra arguments print usage and return 64.
An unresolved calculation alone does not disprove a bound.
The Python check constructs coefficients by polynomial convolution.
Lean uses fourth finite differences. Both share the same subdivision method.

## Proof outline

Order the absolute coordinates a ≥ b ≥ c ≥ d ≥ 0. The proof first
maximises on the closed sorted Chamber 14 region of the unit sphere.
Here d cannot vanish, since then a ≤ 27/100 and the squared norm is
at most 4(27/100)². Compactness and continuity give attainment.
The outside bound extends to d = 0 by adding a small positive number
to all four coordinates and renormalising. When b > 0 the integrated
width is continuous. When b = 0 the section is a unit three-cube.

### Exclusion outside Chamber 14

Homogenise by writing T = (27/100) ||(a,b,c,d)|| and
H = 10000 T² - 729(a²+b²+c²+d²).
For v = (a,b,c,d) with d > 0, put

    N = Σ_{σ ∈ {−1,1}⁴} (∏ᵢ σᵢ) max(σ·v − T, 0)³.

Applying the Irwin–Hall formula to v/‖v‖ divides the cubic numerator
by ‖v‖³ and the denominator by ‖v‖⁴. Since ‖v‖ = 100 T / 27,
the volume is 100 T N / (27·48abcd). Thus it suffices to show

    P = 48·27·120778 abcd - 10000000 T N ≥ 0

on H=0 outside the open chamber. The five starting rays generate the sorted
nonnegative cone with T ≥ 0 by successive differences. A wall having values
of opposite signs on two rays cuts their edge. Replacing either endpoint
by the intersection ray gives two cones covering the original cone.
Iterate until each signed linear form has constant weak sign. If no sign is active,
N vanishes, so the slice has zero volume. The other omitted cones have
exactly the all-positive and four single-negative signs active in their
interiors. Indeed, the largest two-negative sum is L = a+b−c−d and
the smallest single-negative sum is U = −a+b+c+d. Thus L < T < U
is precisely the open Chamber 14 condition.

The exceptional cone's walls T = L and T = U lie in retained
roots 9 and 12 respectively. Start.lean proves these inclusions by
setting the corresponding ray coefficient to zero, also covering L = U.

### Independent executable replay

Scale rays to a common first coordinate. For each homogeneous quartic use
the symmetric four-linear polar form multiplied by 24. Its entries on the
70 unordered ray quadruples are fourth finite differences at zero, or
equivalently monomial coefficients times the product of multiplicity
factorials. Nonnegative entries imply nonnegativity throughout the cone
by multilinearity. Strictly one-signed entries for Ha² exclude H=0.
Otherwise test P or yP-xHcd with integers x,y and y>0. The latter
has the required sign on H=0 by the multiplier lemma. Bisect unresolved
cones along a longest edge. Both children use doubled rays with the
replaced ray equal to the endpoint sum. Multilinearity gives the binomial
update in Replay.lean. No unresolved leaves remain at the proposed bound.

The original rational witness gives 369114732629/305613000000 > 1.20778.
Consequently the maximum lies strictly inside Chamber 14.

### Symmetry

The third_coordinate lemma gives c > 83/200. Hold one of the largest
three coordinates d₀ fixed and vary the other triple A ≥ B ≥ C at fixed
sum and sum of squares. Its numerator is K + 24ABC with K constant
(fixed_triple). If A > B, decrease A slightly to X in (B,A).
The remaining two coordinates Y,Z have sum A+B+C-X and squared sum
A²+B²+C²-X². The discriminant lemma gives a positive discriminant.
Taking the ordered quadratic roots makes Y,Z tend to B,C, including
when B=C. The perturbation stays positive and within the chamber by
openness and permutation symmetry. By product_drop, XYZ < ABC.
By improves, the new volume strictly increases, a contradiction.
If a>b hold c fixed. If b>c hold a fixed. Therefore a=b=c.

Symmetry.lean uses an equivalent algebraic perturbation. For small positive
h set w = (B-C+h(A-C))/(1+h+h²) and use the triple
(A-hw, C+(1+h)w, B-w). This preserves both constraints, including for B=C,
and changes each coordinate by less than 4h.

### One variable

Write u=d/a, r=3+u², s=0.27√r. The volume is
√r ((3+u-s)³-(3-u-s)³-3(1+u-s)³)/(48u).
The chamber condition is 1-u < s < 1+u, a connected interval ending at
u=1. Differentiation gives (1-u)Q(u,s)/(16u²√r), with the cleared
numerator verified by derivative_numerator. Reduction and elimination give
poly(u)=10000(A(u)-s B(u))(A(u)+s B(u)).
A and B are positive on (0,1), since 3+3u-6u² ≥ 0 and 9-3u² > 0.
Thus poly and Q have the same sign there.

Set u=z/(1+z) and multiply by (1+z)^8. The transform lemma gives two
sign changes. Descartes' rule and the two opposite-sign brackets in
bracket prove exactly two roots, both simple. Continuity gives existence.
Given a root in each bracket, Roots.lean proves uniqueness on each side
of 3/4 and the signs between the roots by polynomial comparisons. Both brackets lie in
the chamber. The first root is a local maximum and the second a local
minimum. The endpoint u=1 gives 1.207216333… below the witness.
The other endpoint is excluded by the competing-chamber bound.
Hence the first root in (0.53567753,0.53567754) gives the unique ordered
maximiser. The remaining maximisers follow by symmetry.

The approximate volume 1.20778937074135 is descriptive. The algebraic
root and the volume formula specify the proposed exact answer.
