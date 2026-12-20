# What transfers to slabs and five dimensions?

The Lean proofs cover four-dimensional slabs, five-dimensional
minima near zero and the finite integer grid at 0.27. They use the
same doubled offset as the paper. The larger numerical searches are
separate experiments.

Write Fₙ(x,t) for section volume at x·y = t/2 and Wₙ(x,t) for the
volume of |x·y| ≤ t/2 in the centred unit n-cube, with x a unit normal.
Fubini in orthonormal coordinates with first axis x and central symmetry give

    Wₙ(x,t) = ∫₀ᵗ Fₙ(x,s) ds     (t ≥ 0).

The factor 1/2 from the offset cancels the two symmetric halves. [Coarea.lean](extensions/Coarea.lean)
checks this in every positive dimension. It splits off the coordinate
along the normal by reflection and identifies each fibre isometrically.

## Four-dimensional slabs

[SlabVolume.lean](extensions/SlabVolume.lean) proves `slab4_min`.
[Pair.lean](extensions/Pair.lean) proves the two-coordinate envelope,
both attainments and both equality conditions by comparing pairs of
values algebraically. The [3,516,220 comparisons](slabs/README.md) concern both extrema.
By the section minimum classification, W₄ ≥ t for 0 < t ≤ √2−1,
with equality exactly on the axes. Every non-axis gives a strict inequality
throughout the open integration interval, even when the equal pair ties
at its right endpoint. At zero every slab has volume zero. Integrating a
section upper envelope need not be sharp since the winning normal can vary.

For a normal (a,b,0,0) with a ≥ b ≥ 0 and 0 < t < 1, put s = a+b.
The trapezoidal density gives t/a for t ≤ a−b and otherwise

    W₄ = 1 − (s−t)² / (2(s²−1)).

The first expression increases with s. The derivative of the second is
(s−t)(1−st)/(s²−1)². Hence among normals of support at most two the
minimum is min(t,√2 t−t²/2). The maximum is √2 t−t²/2 up to 1/√2,
then (1+t²)/2 at s = 1/t.

### Near the two-coordinate family

[SlabNear.lean](extensions/SlabNear.lean) proves the plateau, the
quadratic formula, the exact gap and the equality statement for the
whole chamber. The [4,056 extra tests](slabs/README.md) include directions close to
vanishing coordinates. For a sorted nonnegative unit normal (a,b,c,d)
with b > 0 put s = a+b and q = c²+d². When

    a−b+c+d ≤ t ≤ a+b−c−d,

condition on Z = cU+dV for independent uniforms on [−1,1]. Both shifted
thresholds t±Z are on the triangular tails of the two-coordinate density.
Averaging the quadratic tails with E[Z²] = q/3 gives

    W₄ = 1 − ((s−t)² + q/3)/(4ab),
    4ab ((1+t²)/2 − W₄) = (st−1)² + q(t²−2/3).

Thus for √(2/3) < t < 1 throughout this chamber, the moving pair beats
every direction with q > 0. Equality requires q = 0 and st = 1.
On the separate plateau 0 ≤ t ≤ a−b−c−d the same conditioning gives
W₄ = t/a. These arguments leave other chambers open.

## Five-dimensional minima near zero

The [6,278,688 cases per objective](higher/README.md) compare sampled
directions. A different argument extends the four-dimensional lower
bound to 0 ≤ t ≤ 1/10 in five dimensions.

Take d to be the smallest absolute coordinate. If d = 0, integrate
out that coordinate and apply the four-dimensional theorem. Otherwise
write x = (r u,d) up to symmetry, where r = √(1−d²), u is a nonnegative
unit four-vector and L = r ∑ uᵢ. Slicing in the last coordinate gives

    F₅(x,t) = (1/r) average_{s ∈ [t−d,t+d]} F₄(u,s/r).

The graph over the last coordinate and three orthogonal directions in
the four-space has volume factor √(1+(d/r)²) = 1/r.
Set h = (√2−1)r. For |s| ≤ h the integrand is at least one. For
h ≤ |s| ≤ L, interpolating the section at h with the support vertex
at L gives a copy scaled by (L−|s|)/(L−h), using symmetry for s < 0.
The volume scales as its cube. Thus the shortfall below one is at most
3(|s|−h)₊/(L−h), also valid beyond support. Its average is at most

    3 ((d+t−h)₊² + (d−t−h)₊²) / (4d(L−h)).

Here t < h. Since d ≤ 1/√5 < 9/20 and h ≥ 7/20, the sum of the two
positive parts is at most d². If both are positive, their sum is
2d−2h ≤ 2d−7/10 ≤ d². Otherwise use d−1/4 ≤ d². Hence the sum of
squares is at most d⁴. Since L ≥ r and L ≥ 4d, we have L−h ≥ 2d.
The loss is at most 3d²/8 < d²/2 ≤ 1−r.
Consequently F₅ > 1 for full support. The axis alone up to symmetry
minimises sections on this interval and slabs for 0 < t ≤ 0.1.
[Interpolate.lean](extensions/Interpolate.lean) carries out the
contraction in the graph domain. [Section5.lean](extensions/Section5.lean)
computes the actual four-dimensional Hausdorff measure using the
rank-one Gram determinant. [Extrema5.lean](extensions/Extrema5.lean)
transfers both minima to every real unit normal using signed permutations.
At zero every slab has volume zero. The proof reaches 0.1. It does not establish sharpness of that endpoint.

## Rational enclosures at 0.27

The [42,484 integer tuples](higher/README.md) give 40,212 distinct
primitive rays after division by the common divisor. Normalised entries
can be irrational. [GridResult.lean](extensions/GridResult.lean) proves
`Grid.grid_comparison` for every sorted integer tuple with entries
from 1 to 20 and unequal endpoints. The generator supplies square-root
witnesses. Lean checks k² ≤ 10²⁴ ∑vᵢ² < (k+1)², propagates the resulting
bounds through signed fourth and fifth powers and checks the enumeration
including the 20 diagonal tuples. The normalised values satisfy

    1 < section < 1.21655 < diagonal section,
    0.27 < slab < 0.35039 < diagonal slab.

[FiveFormula.lean](extensions/FiveFormula.lean) and
[FiveSlab.lean](extensions/FiveSlab.lean) derive the signed formulas
from the chart, reusing centred differences at each integration.
The comparisons concern all 42,484 nonconstant tuples, including
proportional ones. They give no global optimum over real directions.

A separate [full-support theorem](programme/FullSupport.lean) shows that
a five-dimensional section maximiser at 0.27 cannot have a zero
coordinate. It compares an explicit rational direction to the rigorous
four-dimensional bound, independently of the grid.
