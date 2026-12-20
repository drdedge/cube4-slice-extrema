# Fixed-offset proof checkpoint

Work is restricted to t = 27/100 in the convention a·x = t/2. The
published v1.0.0 paper and the original 32,179-leaf replay remain unchanged.

## Reproduction and trust boundary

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
* The separate analysis file requires Mathlib v4.36.0, commit
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a scratch copy of maximum,
  build Proofs, then use the Mathlib checkout's Lake environment with the
  scratch .lake/build/lib/lean directory prepended to LEAN_PATH. Run
  `lean -DwarningAsError=true analysis/RealBranch.lean` from the scratch
  copy with that environment. Its imports include Maximum and Roots.
  Both real_roots and real_signs were checked separately in this manner.
  The default Std build does not include this file.

## Remaining work in dependency order

1. Assemble the integer leaves into a theorem about the sorted domain.
   Use Subdivision.edge and permute with an explicit positive rescaling
   lemma for the gcd-normalised rays. Derive the starting cone membership
   from consecutive coordinate differences. Check all 16 wall signs at
   each root and prove the active list equals the positive-part sum,
   allowing zero walls. The current Python partition is outside the
   kernel. Do not assume its completeness.
2. Include the empty-sign cone, the exceptional Chamber 14 and every
   boundary. In this triangulation the two sweep boundary faces of
   Chamber 14 share four rays with roots 9 and 12 respectively, counting
   from zero. Check those inclusions formally. Include vanishing
   coordinates by continuity or a separate argument.
3. Use real_signs, factor_sign and derivative_numerator to prove the
   derivative and monotonicity of the symmetric branch. Prove chamber
   membership and the endpoint comparisons. Connect the local bound
   LocalCap to an attained maximum by continuity and compactness.
4. Define the geometric volume in the affine hyperplane and prove its
   equality with the positive-part sum including scaling and the
   zero-coordinate limits. Only then state the geometric maximum.

The compact certificates and the independent executable replay do not by
themselves constitute a kernel proof of the global maximum.
