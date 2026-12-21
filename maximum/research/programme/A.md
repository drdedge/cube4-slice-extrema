# Four-cube phase diagram

The target is [Conjectures 3 and 4, pp. 4–5](https://arxiv.org/pdf/2603.25643#page=4).
Use the paper's parameter t, twice the geometric distance. The [phase table](../phases/README.md)
gives the corrected extrema for all four objectives on [0,2].
This describes the Lean proofs without making a literature priority claim.

[SlabMaximum.lean](../phases/SlabMaximum.lean) proves the maximum for every
nonnegative width, including attainment and all ties. The two crossings
separate the equal pair, diagonal and moving pair. From width one onwards
the maximisers are precisely the normals whose slabs contain the cube.

[OuterMaximum.lean](../phases/OuterMaximum.lean) covers the transition
from the moving pair to the equal pair and then the equal triple.
It gives the sharp Euclidean Hausdorff measure and all equality cases
on (1,1.29]. Together with the earlier intervals this completes the
four-cube section extrema.

The [phase proofs](../phases/README.md) classify equality on the covered intervals.
[SlabMinimum.lean](../phases/SlabMinimum.lean) proves the sharp slab volume,
attainment and all minimisers in a single theorem on [0,2]. The
[certificate notes](../phases/floor-switch.md) explain the three-way comparison.

[Phase4.lean](Phase4.lean) adds the high-offset results. A unit normal x
has slab volume one exactly when the sum of its absolute coordinates
is at most t. This holds in every positive dimension, even on the wall.
If the sum exceeds t, shrink the corner chosen by the signs of x
slightly towards the origin. An open neighbourhood inside the cube
then lies outside the slab. The axis attains one from t = 1 onwards.

Sections are empty strictly beyond the support, so the axis attains
zero for t > 1. At t = 1 its section is still a whole face.
[Support.lean](Support.lean) proves that for t > 1 the minimisers
are exactly those with sum of absolute coordinates at most t. If a
section vanishes, monotonicity makes every further slab increment zero,
so the slab is already full. Conversely, at equality with the support
the second largest coordinate magnitude is positive since t > 1.
The graph integral is then continuous, so its exterior zero value extends
to the supporting plane. This includes nonempty lower-dimensional faces. At t = 2 every unit normal gives section measure zero, since
the section is contained in the singleton consisting of the normal itself.
Every slab has volume one there.

## Alternative search by stationarity

For each support size k from two to four, sort the positive entries and
write P for their product. Fix an active sign set by the hyperplanes
σ·x = t. For sections take degree q = k−1 and for slab complements take
q = k. Let N be the sum over active signs of the product of signs times
(σ·x−t)^q. The objective on the chamber is N/P up to a constant.
Subtracting two Lagrange equations eliminates the sphere multiplier.
Every smooth interior candidate satisfies, for each pair i,j,

    xⱼ²(xᵢ ∂ᵢN − N) − xᵢ²(xⱼ ∂ⱼN − N) = 0.

Indeed, xᵢ times the i-th derivative of N/P equals
(xᵢ ∂ᵢN − N)/P. Keep the sphere equation and all chamber inequalities.
On strata with wall or coordinate ties impose tangent stationarity
using the active linear equations and test singular points separately.
For vanishing entries restart with smaller k before clearing P.
At k = 1 use the face convention directly. These are necessary equations
on smooth strata. A proof by this route would also need root isolation,
treatment of positive-dimensional components and comparison across strata.
The volume proofs instead compare directly with the candidate values.

The [existing searches](../slabs/README.md) provide finite checks.
No exhaustive elimination of the remaining chamber systems is claimed.

## Exact first pass through all fourteen chambers

Run `python -IBS research/programme/angular.py` from maximum.
Add `--unresolved` for the actual strata, identified by support, adjacent
ties, positive signs and zero signs. Each sign vector refers to the
positive coordinates only. The sweep expression is σ·x−t.

The script expands the left side of the stationarity equation above in
nonnegative ray coefficients. A single nonzero polynomial with all
coefficients of one sign excludes stationarity in the relative interior.
The first table gives the sign and coordinate pair for each successful
test in strictly ordered open chambers. For sections it excludes chambers
1, 4 and 9. For slabs it excludes all except 2, 5 and 6. This says
nothing about the walls of those chambers.

For the second table we take all nonempty faces of the starting
subdivision from `mincones.py`, restricting to positive offsets strictly
below support. A sum of the generators represents a relative interior
point. Since every defining linear form has constant weak sign on a
cone, it vanishes at the sum exactly when it vanishes on the whole
face. Group faces with the same ties, support and sign data. Their
combined rays generate the closure of that stratum, by convexity and
coverage. Every relative interior point admits a representation using
all these rays with positive weights, by subtracting a small positive
multiple of their sum first. Thus the coefficient test remains valid.
For q ≥ 2 the truncated power is differentiable even at a sweep wall.
At ties, angular variations may leave the sorted cone but are feasible
on the original sphere. A two-coordinate section kink requires its
own test.

| Support | Section exclusions | Slab exclusions | Strata tested per objective |
| --- | ---: | ---: | ---: |
| 2 | 1 | 2 | 4 |
| 3 | 13 | 8 | 24 |
| 4 | 56 | 104 | 132 |

These are exact integer calculations in Python. The [refined screen](../phases/README.md)
excludes 39 of the remaining 136 cases, certifies stationary points somewhere
in 96 and separates one kink, treated in Lean by PairSection.
No Lean proof of this derivative screen or exhaustive root count is claimed.
