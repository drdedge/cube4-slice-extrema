# Fixed-offset proof checkpoint

This checkpoint covers t = 27/100 in the convention a·x = t/2. The
published papers and the original 32,179-leaf replay remain unchanged.

## Result

[Cube4Maximum.global_maximum](analysis/Global.lean) has no hypotheses.
It supplies a real root u in (0.53567753, 0.53567754), a unit normal
(1,1,1,u)/√(3+u²) and its exact volume `branchVolume u`. It bounds every
unit normal and proves equality if and only if its absolute coordinates
are a permutation of the displayed normal's. The axiom report contains
only propext, Classical.choice and Quot.sound.

The geometric definition uses the Euclidean volume element of an affine
parametrisation. The [variable-offset extension](research/README.md)
proves agreement with Mathlib’s normalised Euclidean Hausdorff measure
for all real offsets. The decimal approximation is descriptive.

## Reproduce from maximum/

Use Lean 4.36.0 and Python 3. In PowerShell run

    ./check.ps1 -KernelCover

Keep the printed build directory. This completes the independent Std
proof, the controls and the executable cross-checks. For the real and
geometric proofs use a clean Mathlib v4.36.0 checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with its Lake dependencies
and compiled modules available. For example, run `lake exe cache get` in
that checkout, then from this directory run

    python -IBS check_analysis.py "<build directory>" "<Mathlib checkout>"

This builds every analysis module into a fresh subdirectory, with warnings
as errors. It imports the generated Partition.olean, checks the final
axiom report and prints the output path. The two paths are local inputs.
Use a fresh Std build from the same revision. Run `bash paper/check.sh`
from the repository root in a clean LF checkout for the paper checks.

## Certificate construction

* Run `./check.ps1 -KernelCover` in PowerShell from this directory.
  This builds outside the source tree. The compact certificate uses the
  Python standard library. The optional search script requires NumPy,
  SciPy and SymPy. It is unnecessary for validation.
* `cover.json` is the ordered list of 16 trees. Each branch is
  [i,j,left,right]. Its split ray is proportional to V[j][0] V[i] +
  V[i][0] V[j]. The first child replaces ray i, the other replaces j.
  Each leaf stores [k,M00,...,M44] in row-major order.
* `emit.py` rebuilds the sorted chamber partition, choosing the wall
  with fewest crossing pairs first. It then checks the 406 leaves by
  exact polynomial convolution. The independent Lean implementation
  evaluates symmetrised four-linear forms. At each leaf the test is
  coefficientwise nonnegativity of kP + H(x,x) xᵀMx for k positive,
  or strict positivity for k zero. H vanishes on the target surface.
  P is the cleared numerator for the upper bound 1.20778.
* `run_batches.py` emits 41 Lean files and invokes two Lean processes
  at most. Each terminal theorem uses decide +kernel. The emitted facts
  check concrete inputs to Integer.lean's tests. The theorem tested proves
  the implication for all nonzero feasible points in the integer-generated
  cone over an ordered field. It assumes the supplied active-sign list.
* `generate.py` is optional. Run it in a new scratch directory if needed.
  Its linear programme proposes multipliers. The checked-in numbers are
  rechecked exactly. Different solvers may propose different certificates.
* `assemble.py` emits Partition.lean. Every branch instantiates
  `splitI` with positive integers p, q and g and a checked equality
  p u + q v = g w. Both children must prove the same bound. Neither
  the Python search nor its choice of wall is a proof premise.

## Proof dependencies

1. Start, Split and Walls connect the 406 terminal tests to
   `sorted_partition`. The empty cone is impossible. On the exceptional
   cone the two weak boundary faces lie in roots 9 and 12, indexed from
   zero. The resulting alternative is strict Chamber 14 or the cleared
   bound. Division is used only where the coordinates are positive.
2. Chamber and LocalSort pass the polynomial bound to Symmetry even
   for nearby perturbations in a different order. Compact proves
   attainment on the closed sorted chamber, where the last coordinate
   stays positive. Exclusion rules out its boundary at a maximum.
   Derivative, Monotone, Peak and Ratio connect the real root signs to
   the exact branch maximum. Sorted combines these arguments.
3. Chart, Plane and Isometry give a bijective affine chart for the
   original plane and preserve the Gram matrix. The doubled free
   coordinates give the factor 1/(8a). Width, Ramp and Graph integrate
   out the three variables. Scaling proves the positive-part identity
   for a normal of length r after normalisation. Degenerate checks the
   lower-dimensional formulae, including the axis value 1.
4. ContinuousGraph and Limit extend the exclusion bound to d = 0 when
   b > 0. Volume handles the axis directly. Global uses the signed
   permutation isometry and proves both directions of the equality case.
