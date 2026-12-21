# Four-cube sections and slabs

The [coverage table](../programme/A.md) covers all four objectives. Here t is twice
the distance of the cutting plane from the centre, or the full width of a
centred slab. Coordinates below are sorted absolute values of a unit normal.
Write r = √(2−t²) and u = 2(√2−1). Let Eₖ denote k equal positive
coordinates of size 1/√k followed by zeros.

The [minimum comparison](RestPhase.lean) isolates two crossings
p ∈ (0.640,0.641) and q ∈ (0.814,0.815). The [first maximum
crossing](BridgeFinal.lean) lies at h ∈ (0.125055,0.125056) and the
[late crossing](RangeFinal.lean) at s ∈ (1.39,1.4).
For t > 1 put S = min(√2, t+√(t²−1)). Write k ∈ (1.2835760494,1.2835760495)
for the [pair to triple crossing](HandoffCross.lean).
For the slab minimum write v ∈ (1.0129201884,1.0129201885) and
w ∈ (1.0995249689,1.0995249690) for the [last two crossings](SwitchCross.lean).
At each shared crossing both listed classes attain the extremum.

| Objective | Range | Value | All optimisers up to symmetry |
| --- | --- | --- | --- |
| [Maximum section](BridgeFinal.lean), [zero](LowMax.lean) | [0,h] | 2/(r+t) | ((r+t)/2,(r−t)/2,0,0) |
| [Maximum section](BridgeFinal.lean) | [h,0.258] | 4/3−2t²+t³ | E₄ |
| [Maximum section](PeakEnd.lean) | (1/√13,1] | 2/(r+t) | ((r+t)/2,(r−t)/2,0,0) |
| [Maximum section](OuterMaximum.lean) | (1,k] | (S−t)/(S²−1) | (a,b,0,0) with a+b = S |
| [Maximum section](HandoffFinal.lean) and [continuation](RangeFinal.lean) | [k,s] | 3√3(√3−t)²/8 | E₃ |
| [Maximum section](CrestFinal.lean), [transition](RangeFinal.lean) | [s,2) | (2−t)³/3 | E₄ |
| [Minimum section](MidMinFinal.lean) and [continuation](RestPhase.lean) | (√2−1,p] | √2−t | E₂ |
| [Minimum section](RestPhase.lean) | [p,q] | 3√3(3+t²)/8−9t/4 | E₃ |
| [Minimum section](RestPhase.lean) | [q,1] | 4/3−2t²+t³ | E₄ |
| [Maximum slab](SlabMaximum.lean) | (0,α] | √2 t−t²/2 | E₂ |
| [Maximum slab](SlabMaximum.lean) | [α,β] | 4t/3−2t³/3+t⁴/4 | E₄ |
| [Maximum slab](SlabMaximum.lean) | [β,1) | (1+t²)/2 | (a,b,0,0) with a+b = 1/t |
| [Maximum slab](SlabMaximum.lean) | [1,∞) | 1 | Sum of absolute coordinates at most t |
| [Minimum slab](FirstSlab.lean) | (0,u] | t | Axis, joined by (1,1,0,0)/√2 at u |
| [Minimum slab](SlabMinimum.lean) | [u,v] | √2 t−t²/2 | E₂ |
| [Minimum slab](SlabMinimum.lean) | [v,w] | 1−√3(√3−t)³/8 | E₃ |
| [Minimum slab](SlabMinimum.lean) | [w,2) | 1−(2−t)⁴/12 | (1,1,1,1)/2 |

The [earlier results](../README.md) cover the section maximum between
0.258 and 1/√13 and minimum through √2−1. Above 1 the [minimum
section](../programme/Support.lean) vanishes exactly when the sum of
the absolute coordinates is at most t.

All slabs tie at zero. All directions tie for both objectives at 2.
For the maximum, [SlabCross](SlabCross.lean) isolates
α ∈ (0.2220040132,0.2220040133) and β ∈ (0.8289090603,0.8289090604).
At each crossing exactly the two adjacent families tie.
For the minimum, the tie at u is a genuine change. For u < t < 1 the equal
pair already gives less slab volume than the axis.

## Conditioning on the largest coordinate

For t > 1 let a be the largest magnitude and R = √(1−a²). If the third
magnitude is positive, put w = min((t−a)/R, 4/5). The two opposite
sections and the central slab in the remaining coordinates give

    2a V(t) + slabAt((b,c,d,0)/R, w) ≤ 1.

[TailIntegral](TailIntegral.lean) proves this by integrating the three
interval lengths. Since 4/5 < 2(√2−1), the [first slab minimum](FirstSlab.lean)
is strict for this residual normal. If w = 4/5 then V(t) < 1/5, below
the equal pair throughout (1,1.07]. Otherwise V(t) is strictly below
(a+R−t)/(2aR), the two-coordinate value at sum a+R. Maximising over
that sum gives S. At t = 3/(2√2) the moving pair becomes the equal pair.
The [strict bound](Residual.lean) and [pair classification](PairSection.lean)
therefore exclude every other normal without a new partition.

On [1.07,1.29], [72 leaves](range_cert.py) compare each direction
against either the equal pair or the equal triple. The losses are
((a−b)²+c²)/10⁷ and ((a−c)²+d²)/10⁷ respectively. They vanish only
on the corresponding orbit. [HandoffBound](HandoffBound.lean) proves
the comparisons and [HandoffFinal](HandoffFinal.lean) extends them to
zero coordinates. [OuterMaximum](OuterMaximum.lean) joins the two
arguments and transfers the result to Euclidean Hausdorff measure.

## Proofs

* [SlabEnvelope](SlabEnvelope.lean) covers [5/29,0.23] and [0.82,√(9/10)].
  If a ≥ b ≥ c ≥ d ≥ 0 are the sorted magnitudes, the volume falls below
  the larger of the diagonal and best pair values by at least
  min(c²,(a−d)²)/1000000. This margin survives the limit d → 0.
  Equality therefore forces c = 0 or a = d. [SlabWinners](SlabWinners.lean)
  applies the exact pair and diagonal formulae in these two cases.
* [EnvelopeEstimates](EnvelopeEstimates.lean) reduces the comparisons to
  homogeneous polynomial inequalities. Near the moving pair, subtracting
  a nonnegative multiple of (S−t(a+b))² before testing coefficients
  captures the equality condition, where S is the squared norm.
  [The checker](EnvelopeCheck.lean) uses 41 [early](envelope_early.json),
  82 [middle](envelope_mid.json) and 391 [late](envelope_late.json) leaves.
  The split at t² = 0.687091 lets the middle proof use a quadratic lower
  bound on the diagonal. The corresponding width √0.687091 lies just above β.

* [PairSection](PairSection.lean) treats normals with at most two nonzero
  coordinates, including the kink and the face at t = 1. The small-offset
  proofs exclude every larger support by a strict inequality. The polynomial
  bounds in [LowBound](LowBound.lean) and [SmallSlab](SmallSlab.lean) retain a
  term proportional to the square of the third magnitude. This matters when
  the fourth magnitude tends to zero. [emit_low.py](emit_low.py) generates
  120 section and 84 slab leaves, plus another 250 slab leaves covering
  directions outside the initial cone. The [minimum](MidMinFinal.lean)
  uses 25 leaves through 16/25 and 68 more through 1.
* For the high slab maximum, [96 leaves](high.json) control the region
  outside the pair chamber and the full slab. Ten leaves need a squared
  polynomial subtracted before coefficient comparison. The exact pair
  formula in [SlabNear](../extensions/SlabNear.lean) supplies the equality
  test in the remaining active chamber.
* For the slab minimum, [MinFinal](MinFinal.lean) reduces the interval to
  the single endpoint u using the non-increasing section density. At u,
  [MinNear](MinNear.lean) handles the axis and pair chambers analytically.
  Away from them the slab volume is at least 0.82842720, strictly above u.
  [MinLink](MinLink.lean) uses 0.68629150 < u² < 0.68629151 and passes
  the uniform margin to vanishing coordinates by continuity. The 185 leaves
  in [slab_min.json](slab_min.json) use integer polynomial comparisons.
  [SlabMinCheck](SlabMinCheck.lean) checks the multipliers and
  [emit_min.py](emit_min.py) constructs the proof of coverage.
  The [next two switches](floor-switch.md) use 191 further leaves.
  [SlabMinimum](SlabMinimum.lean) assembles the interval proofs and
  classifies minimisers for the actual slab measure on [0,2].
* From √3 onwards only one corner can contribute to a positive section.
  Pairwise quadratic means give the diagonal comparison. Below √3 the
  [small-coordinate estimate](Tiny.lean) treats the extra cap for sections.
  For slabs the [quartic argument](FloorRaw.lean) handles two caps directly.
  The [Hausdorff identity](../measure/Hausdorff.lean) applies to the
  section density throughout.

Run the [research checker](../README.md#reproduction) without the paper-only
flag. It builds the additional partitions and rejects a mutation in each.
No numerical optimiser is used for these Lean proofs.

## What the 136 cases decide

Run `python -B research/phases/refine.py --details` from maximum with NumPy,
SciPy and SymPy installed. This optional Python calculation refines the
[angular screen](../programme/A.md). Each case fixes a support, coordinate
ties, active signs, sweep walls and objective. The offset can vary within
the case. The test asks whether the angular derivatives vanish somewhere
for variations within the support, holding the offset fixed when taking
derivatives.

| Support | Objective | Excluded | Stationary somewhere | Kink |
| --- | --- | ---: | ---: | ---: |
| 2 | Section | 0 | 2 | 1 |
| 2 | Slab | 0 | 2 | 0 |
| 3 | Section | 2 | 9 | 0 |
| 3 | Slab | 2 | 14 | 0 |
| 4 | Section | 28 | 48 | 0 |
| 4 | Slab | 7 | 21 | 0 |
| Total | Both | 39 | 96 | 1 |

The 96 comprise 14 equal-coordinate cases, three identities, 46 sign
crossings and 33 Poincaré–Miranda boxes. Numerical searches propose
witnesses. For a box, the exact Jacobian at its centre has determinant D
different from zero. Multiplying the equations by its adjugate leaves
a linear part D times the displacement. An absolute coefficient bound
on the remainder is smaller than |D| times the radius, giving opposite
signs on each pair of faces. Three exclusions require splitting at a
coordinate equal to t and checking both sides and the wall.

[Angular](Angular.lean) proves the smooth necessary condition in Lean.
[TripleSection](TripleSection.lean), [TripleSlab](TripleSlab.lean),
[SectionCritical](SectionCritical.lean) and [SlabCritical](SlabCritical.lean)
prove selected reductions. The [section](section-critical.md) and
[slab](slab-critical.md) notes include further arguments on paper.

The Python screen has no Lean completeness theorem. A stationary witness
does not count the roots at a specified offset or compare their values.
The global volume bounds above are independent of this screen.
