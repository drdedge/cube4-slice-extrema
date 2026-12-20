# Four-cube sections and slabs

The [coverage table](../programme/A.md) lists the open intervals. Here t is twice
the distance of the cutting plane from the centre, or the full width of a
centred slab. Coordinates below are sorted absolute values of a unit normal.
Write r = √(2−t²) and u = 2(√2−1).

| Objective | Range | Value | All optimisers up to symmetry |
| --- | --- | --- | --- |
| [Maximum section](LowMax.lean) | [0,1/9] | 2/(r+t) | ((r+t)/2,(r−t)/2,0,0) |
| [Maximum slab](SmallSlab.lean) | (0,1/7] | √2 t−t²/2 | (1,1,0,0)/√2 |
| [Minimum slab](FirstSlab.lean) | (0,u] | t | Axis, joined by (1,1,0,0)/√2 at u |
| [Maximum section](Deep.lean) | [√3,2) | (2−t)³/3 | (1,1,1,1)/2 |
| [Minimum slab](DeepSlab.lean) | [√3,2) | 1−(2−t)⁴/12 | (1,1,1,1)/2 |

All slabs tie at zero. All directions tie for both objectives at 2.
The cut-offs 1/9, 1/7 and √3 bound these proofs. They do not identify
transitions. The tie at u is a genuine change. For u < t < 1 the equal
pair already gives less slab volume than the axis.

## Proofs

* [PairSection](PairSection.lean) treats normals with at most two nonzero
  coordinates, including the kink and the face at t = 1. The small-offset
  proofs exclude every larger support by a strict inequality. The polynomial
  bounds in [LowBound](LowBound.lean) and [SmallSlab](SmallSlab.lean) retain a
  term proportional to the square of the third magnitude. This matters when
  the fourth magnitude tends to zero. [emit_low.py](emit_low.py) generates
  120 section and 84 slab leaves.
* For the slab minimum, [MinFinal](MinFinal.lean) reduces the interval to
  the single endpoint u using the non-increasing section density. At u,
  [MinNear](MinNear.lean) handles the axis and pair chambers analytically.
  Away from them the slab volume is at least 0.82842720, strictly above u.
  [MinLink](MinLink.lean) uses 0.68629150 < u² < 0.68629151 and passes
  the uniform margin to vanishing coordinates by continuity. The 185 leaves
  in [slab_min.json](slab_min.json) use integer polynomial comparisons.
  [SlabMinCheck](SlabMinCheck.lean) checks the multipliers and
  [emit_min.py](emit_min.py) constructs the proof of coverage.
* In the deep range only a single corner can contribute to a positive
  section. Pairwise quadratic means give the sharp diagonal comparison.
  Integrating the missing tail up to 2 reverses the inequality for slabs.
  The [Hausdorff identity](../measure/Hausdorff.lean) applies to the
  section density throughout.

Run the [research checker](../README.md#reproduction) without the paper-only
flag. It builds the three partitions and rejects a mutation in each.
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
For the open intervals the remaining task is to bound all directions, or
isolate every competing branch, check support changes and walls, compare
values, and prove attainment and the full equality sets.
