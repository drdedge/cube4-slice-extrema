# Variable-offset sections of the four-cube

Let x be any real unit normal and t the offset parameter. The section
is the part of the centred unit cube satisfying x·y = t/2. All statements
below use this convention, including the endpoints. Equivalence of normals
means equality of the multisets of their absolute coordinates.

See the [phase table](programme/A.md) for current coverage and the
[additional proofs](phases/README.md) for all four extrema on [0,2].
The [phase diagram](programme/A.md) summarises the transitions.
These extensions go beyond the published v2.1.0 results.

## Maximum and the missing branch

[VariableMaximum.lean](interval/VariableMaximum.lean) proves
`Cube4Maximum.IntervalA.variable_maximum`. There is a unique transition
τ satisfying

    0.2581852 < τ < 0.2581853.

Write n(u) = (1,1,1,u)/√(3+u²). Then n(1) is the diagonal. For each
t in [0.258, 1/√13), the relevant root u lies in (1/2, 63/100) and solves
Q(u, t√(3+u²)) = 0, with Q defined in [Maximum.lean](../Maximum.lean).
The root is unique on that interval by strict monotonicity in
[IntervalA.lean](interval/IntervalA.lean).

| Offset parameter | All maximisers up to signed permutations |
| --- | --- |
| 0.258 ≤ t < τ | n(1) |
| t = τ | n(1) and n(u) |
| τ < t < 1/√13 | n(u) |

The exact maximum is `max (branchVolume t u) (branchVolume t 1)`.
[Phase.lean](interval/Phase.lean) defines the comparisons on either side
of τ. [Envelope.lean](interval/Envelope.lean) defines the classification,
including both directions of the equality condition.

At t = 1/√13 the theorem `upper_tie` proves the global value
√13/3. [Tie.lean](interval/Tie.lean) exhibits (3,2,0,0)/√13 and
(2,2,2,1)/√13 as inequivalent attaining normals. [MaxOrbit.lean](equality/MaxOrbit.lean)
proves these are all the maximisers in `upper_iff` and `hausdorff_upper_iff`.

[Inside.lean](equality/Inside.lean) excludes the open exceptional chamber.
On its boundary and elsewhere in the exterior, 68 new terminal tests
strengthen the polynomial bound by a product of squared distances to
the two attaining rays at the given offset. The correction also contains
the product of the four coordinates. [Positive.lean](equality/Positive.lean)
uses strict positivity of that product. [MaxZero.lean](equality/MaxZero.lean)
handles vanishing coordinates separately by rescaling to offset parameter
one and bounding the three-coordinate formula.

For 1/√13 < t ≤ 1, [PeakEnd.lean](phases/PeakEnd.lean) proves that
the unique sorted maximiser is ((r+t)/2,(r−t)/2,0,0), where r = √(2−t²).

### Why the exterior bound works uniformly

For D = 1/13 − t² the comparison function is

    B(t) = 1/3 − 169D/96 − 9D²/(1−6D).

[Trial.lean](interval/Trial.lean) finds a strict interior competitor
with t times its volume greater than B(t). The competitor has u = 1/2 + v
and t√(3+u²) = 1/2 − v/3 for 0 < v ≤ 1/10. It avoids any need for a
fixed positive margin as the upper transition approaches.

[Exterior.lean](barrier/Exterior.lean) proves that t times the volume
is at most B(t) outside strict Chamber 14. Clearing denominators
gives a homogeneous polynomial of degree eight. For S the squared
normal length and T the homogenised offset, put H = S − 13T² and
G = 3367S − 25000H. The proof uses H ≥ 0 and G ≥ 0. The 83 leaves
comprise 62 direct coefficient checks, 16 checks with nonnegative
sextic multipliers and five exclusions. [Poly.lean](barrier/Poly.lean)
proves the sparse polynomial operations sound. Python emits the proof
terms and independently checks integer coefficients.

Compactness gives an ordered maximiser. The two-coordinate plateau
competitor and strict exterior exclusion give the lower bound needed
for [the symmetry argument](interval/SymParam.lean). This leaves only
the one-variable family. The derivative signs on [1/2, 0.63] and
[Tail.lean](interval/Tail.lean) exclude every parameter except the first
root and the diagonal. The Chamber 14 expression minus the diagonal
value increases strictly with t at every fixed u in [1/2, 0.63].
This comparison uses the algebraic extension beyond the chamber wall. Connectedness, compactness
and the rational inequalities in [Bracket.lean](interval/Bracket.lean)
locate the unique change of winner. [Upper.lean](interval/Upper.lean)
handles the limit at the right endpoint.

## Minimum on the first interval

[Minimum.lean](minimum/Minimum.lean) proves
`Cube4Maximum.minimum_first_interval`. For every 0 ≤ t ≤ √2−1 the minimum
is exactly 1, attained by the coordinate axis. This is the first minimum
interval in [Conjecture 3](https://arxiv.org/pdf/2603.25643#page=4).
[MinClass.lean](equality/MinClass.lean) carries the strict margin through
the boundary by continuity. [MinOrbit.lean](equality/MinOrbit.lean) proves
`minimum_iff` and `hausdorff_minimum_iff`. Up to signed permutations the
axis is the only minimiser below √2−1. At √2−1 the direction
(1,1,0,0)/√2 also minimises and there are no other orbits.

The 67 terminal certificates at the endpoint check both rational bounds
on 10¹⁰(√2−1)², namely 1715728752 and 1715728754. The sign of the
quadratic multiplier determines which bound is used. Two remaining
regions have direct formulae and the empty region is infeasible.
[Joint.lean](interval/Joint.lean) gives the continuity needed at vanishing
coordinates. [Sliding.lean](continuity/Sliding.lean) proves that the
volume for a fixed ordered normal is non-increasing with t ≥ 0 by
comparing integrals on translated intervals.

## Hausdorff measure

[Domain.lean](measure/Domain.lean) defines `cubeSection` in
`EuclideanSpace ℝ (Fin 4)`. For every unit normal and every real t,
[Hausdorff.lean](measure/Hausdorff.lean) proves

    μHE[3] (cubeSection x t) = ENNReal.ofReal (volumeAt x t).

Here μHE is Mathlib's Euclidean Hausdorff measure, normalised to agree
with Lebesgue measure in the model space. Raw μH uses a different
convention. [Gram.lean](measure/Gram.lean) identifies the linear
volume factor. [Pack3.lean](measure/Pack3.lean) transports product
Lebesgue measure to Euclidean three-space. [Fubini3.lean](measure/Fubini3.lean)
checks the bounded domain and integral order. The equality holds in
the extended nonnegative reals before conversion to a real number.

[Extrema.lean](measure/Extrema.lean) gives `hausdorff_maximum` at 0.27,
`hausdorff_branch` above the first transition and `hausdorff_minimum`
on the first minimum interval.

## Slabs and supplements

[The slab proof](extensions/SlabVolume.lean) gives the minimum t for
0 < t ≤ √2−1 with only axes attaining it. At t = 0 every slab ties. The [first slab transition](phases/FirstSlab.lean) extends this lower bound to 2(√2−1), where the equal pair also attains it.
[Extensions](Extensions.md) explains the two-coordinate envelope,
the near-degenerate chamber, five-dimensional minima and the verified
integer grid. The [research programme](programme/README.md) covers
remaining phases, general dimensions, moments and certificate search.

## Reproduction

Use Lean 4.36.0, Python 3 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run the
[fixed-offset checks](../CHECKPOINT.md) from maximum, with the
Mathlib cache installed. Then, still from maximum, run

    python -IBS research/check.py "<directory printed by check_analysis.py>" "<Mathlib checkout>"

Use the full command for all phase proofs. The optional `--paper-only` flag runs only the v2.0.0 core and omits the new phase theorems. The first argument ends in analysis-... and its parent contains batches.
Use matching clean build products. The script builds into a new temporary
directory, generates 218 paper terminal proofs and 2,215 further phase proofs in the full run and checks the assembled
theorems with warnings as errors. The three paper negative controls change a
scale, change a sextic coefficient and remove the endpoint multipliers. The supplement also changes a square-root witness and corrupts one leaf in each of the 22 additional partitions.
The expected axiom report for the extrema is propext,
Classical.choice and Quot.sound. The original Std-only check remains
independent. The degree-eight batches can use several GB per process.
Set BARRIER_JOBS, STRICT_JOBS, LOW_JOBS and GRID_JOBS to 1 for serial execution.
Each defaults to 2. Allow about 9 GB per grid worker. The 40 grid
batches are generated in the temporary directory.

On a machine with spare memory, try four phase workers. In PowerShell
set `$env:LOW_JOBS = "4"` before running the full command. In a POSIX
shell use `export LOW_JOBS=4`. This changes the number of independent
Lean processes, leaving the certificates and kernel checks unchanged.
Keep the grid setting separate as those workers can use more memory.

The optional optimiser scripts require third-party packages and are
unnecessary for verification. Run searches in scratch copies to keep
the checked-in certificates intact.

## Counterexample searches

See [four-dimensional slabs](slabs/README.md) and
[five-dimensional sections and slabs](higher/README.md). These finite
searches found no counterexample. They establish no universal bound
for slabs or five-dimensional sections.
