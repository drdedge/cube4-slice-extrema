# A change of maximising direction for hyperplane sections of the four-cube

[Paper](https://github.com/drdedge/cube4-slice-extrema/releases/download/v2.1.0/paper.pdf) · [Supplement](https://github.com/drdedge/cube4-slice-extrema/releases/download/v2.1.0/supplement.pdf) · [v2.1.0 DOI](https://doi.org/10.5281/zenodo.25467068) · [Zenodo series](https://doi.org/10.5281/zenodo.25462545) · [Interactive geometry](https://dave-edgeley.uk/research/cube4/)

## Version 2.1.0

The section is cut at distance t/2 from the centre of the unit four-cube.
The slab between the two parallel cuts has width t.

On [0.258,1] the largest section changes direction twice. The diagonal
first ties a tilted normal proportional to (1,1,1,u) at
0.2581852 < τ < 0.2581853. The tilted family wins until t = 1/√13,
where (2,2,2,1)/√13 and (3,2,0,0)/√13 tie. The two-coordinate family
then wins through t = 1. The classification includes all equality cases
up to signed permutations.

A face diagonal ties the axis for the least section volume at √2−1,
but for the least slab volume the same tie occurs at 2(√2−1).
At t = 1/2 the face diagonal minimises the section while the axis
minimises the slab.

| Objective | Intervals proved in v2.1.0 | Complement within [0,2] |
| --- | --- | --- |
| Minimum section | [0,16/25] and (1,2] | (16/25,1] |
| Maximum section | [0,1/9], [0.258,1] and [17/10,2] | (1/9,0.258) and (1,17/10) |
| Minimum slab | [0,2(√2−1)] and [5/3,2] | (2(√2−1),5/3) |
| Maximum slab | [0,5/29] and [√(9/10),2] | (5/29,√(9/10)) |

## Current proof development

The [phase table](maximum/research/phases/README.md) extends all four
objectives to the full range, including ties. These extensions are
unreleased. The DOI above identifies the earlier results in the table.

The [paper](paper/paper.tex) and [supplement](paper/supplement.tex) concern the four-cube.
Build both with `make -C paper pdf`. Follow the [fixed-offset build](maximum/CHECKPOINT.md)
and then the [variable-offset instructions](maximum/research/README.md)
using Lean 4.36.0 with Mathlib. Run the full checker. The legacy
`--paper-only` option stops after the v2.0 core and skips the phase proofs.
The [additional experiments and proofs](maximum/research/Extensions.md) and
[research programme](maximum/research/programme/README.md) are separate.

## Fixed-offset maximum

At `t = 27/100`, the rational counterexample falls just short of the
maximum. The [revised manuscript](paper/paper.tex) gives a formalised
proof that the unique ordered maximiser is proportional to `(1,1,1,u)`,
with `0.53567753 < u < 0.53567754` and volume approximately
**1.20778937074135**.

[Zenodo v1.1.0](https://doi.org/10.5281/zenodo.25464335) · [Zenodo DOI for v1.0.0](https://doi.org/10.5281/zenodo.25462546) · [v1.0.0 PDF](https://github.com/drdedge/cube4-slice-extrema/releases/download/v1.0.0/paper.pdf)

The [Lean theorem](maximum/analysis/Global.lean) proves the global bound,
attainment and equality precisely up to signed permutations for all real
unit normals. It defines Euclidean section volume by integrating in an
affine chart with the Gram determinant factor. The [verification guide](maximum/CHECKPOINT.md)
covers both the independent Std partition check and the Mathlib proof.
The original `bash paper/check.sh` checks the witness, formulae, controls
and file integrity separately.

## Related work and data

An [indexed abstract attributed to Z. He](https://api.openalex.org/works/W7250209339)
reports a different counterexample on 10 December 2026. The
[Zenodo deposit](https://zenodo.org/records/25065328) is no longer available.
The supplement independently verifies the arithmetic from the abstract.

To compare the volume, second and fourth moment lists in the
[authors' data](https://github.com/RainCamel/slab_of_the_poly_norms/tree/1b86554c6ba6a3e30e3124aeb7e0006065f01fbd),
run the optional command below with SymPy 1.14.0 and a local checkout
of that revision. Each order has its own slab-to-slice permutation.

    python -B c4moment_audit.py PATH_TO_CHECKOUT

## Original results

This package checks the arithmetic counterexample to **Conjecture 3** in Lean 4 and audits **Conjectures 3 & 4** in Rust. Both conjectures are from the paper
by Brandenburg–De Loera–Luo–Meroni, *Critical moments of slices and slabs of the
cube (and other polyhedral norms)*, `arXiv:2603.25643v2` (1 Jul 2026).

> **Bottom line:**
> 1. **Conjecture 3 (4D cube slice global maximum) is FALSE.** We give an exact
>    rational counterexample strictly between the sweep walls of Chamber 14 (`f₁₄^{(0,4)}`),
>    verified with zero floats in Python (`verify_formulas.py`) and formally
>    certified with zero axioms on **Lean 4 v4.36.0** in a 3-layer pure-Std
>    package (`lean/{Spec,Cert,Bridge}.lean`, compatibility wrapper
>    `lean/Cube4Cert.lean`, negative controls `lean/TamperTest.lean`).
> 2. **Appendix A.3.2 contains a 10-index label permutation erratum** in the
>    slab formulas `g₁..g₁₄` relative to Table 7 and Appendix A.3.1 (all 14
>    polynomials themselves are algebraically exact).
> 3. **Conjecture 4 (slabs) and Conjecture 3 minimum** show zero violations in
>    dense multi-start numerical scans and are globally certified within
>    explicit margin `eps = 1/20` across all 14 chambers and boundary walls by
>    our exact outward-rounded Rust `i128`/`U256` branch-and-bound prover.

---

## 1. Exact Statements of Conjectures 3 & 4 (`arXiv:2603.25643v2`)

For the centered unit 4-cube `B_∞^4 = [-1/2, 1/2]^4`, `a ∈ S³`, `t ∈ [0, 2]`:
`slice(a, t) = B_∞^4 ∩ {⟨a, x⟩ = t/2}` and `slab(a, t) = {x ∈ B_∞^4 : |⟨a, x⟩| ≤ t/2}`.

### Conjecture 3 (Slices)
- **Absolute minimum:**
  - `(1, 0, 0, 0)` on `0 ≤ t ≤ t₃`: `1`
  - `1/√2 (1, 1, 0, 0)` on `t₃ ≤ t ≤ t₄`: `√2 - t`
  - `1/√3 (1, 1, 1, 0)` on `t₄ ≤ t ≤ t₅`: `(3√3/8)(t² - 2√3 t + 3)`
  - `1/2 (1, 1, 1, 1)` on `t₅ ≤ t ≤ t₆`: `t³ - 2t² + 4/3`
  - `(1, 0, 0, 0)` on `t₆ < t ≤ 2`: `0`
- **Absolute maximum:**
  - `1/2 (√(2-t²)+t, √(2-t²)-t, 0, 0)` on `0 ≤ t ≤ t₁`: `(√(2-t²) - t)/(1 - t²)`
  - `1/2 (1, 1, 1, 1)` on `t₁ ≤ t ≤ t₂`: `t³ - 2t² + 4/3`
  - `1/2 (√(2-t²)+t, √(2-t²)-t, 0, 0)` on `t₂ ≤ t ≤ t₆`: `(√(2-t²) - t)/(1 - t²)`
  - `1/2 (t+√(t²-1)+ξ(t), t+√(t²-1)-ξ(t), 0, 0)` on `t₆ < t ≤ t₇`: `(t - √(t²-1))/2`
  - `1/√2 (1, 1, 0, 0)` on `t₇ ≤ t ≤ t₈`: `√2 - t`
  - `1/√3 (1, 1, 1, 0)` on `t₈ ≤ t ≤ t₉`: `(3√3/8)(t² - 2√3 t + 3)`
  - `1/2 (1, 1, 1, 1)` on `t₉ ≤ t ≤ 2`: `(2 - t)³/3`
  where `ξ(t) = √(-2t² - 2t√(t²-1) + 3)` and
  `(t₁..t₉) ≈ (0.125056, 0.273861, 0.414214, 0.640925, 0.814905, 1, 1.060660, 1.283576, 1.394616)`.

### Conjecture 4 (Slabs)
- **Absolute minimum:**
  - `(1, 0, 0, 0)` on `0 ≤ t ≤ τ₂`: `t`
  - `1/√2 (1, 1, 0, 0)` on `τ₂ ≤ t ≤ τ₅`: `√2 t - t²/2`
  - `1/√3 (1, 1, 1, 0)` on `τ₅ ≤ t ≤ τ₆`: `1 + (√3/8)(t - √3)³`
  - `1/2 (1, 1, 1, 1)` on `τ₆ ≤ t ≤ 2`: `1 - (2 - t)⁴/12`
- **Absolute maximum:**
  - `1/√2 (1, 1, 0, 0)` on `0 ≤ t ≤ τ₁`: `√2 t - t²/2`
  - `1/2 (1, 1, 1, 1)` on `τ₁ ≤ t ≤ τ₃`: `(t/12)(16 - 8t² + 3t³)`
  - `1/(2t) (1+√(2t²-1), 1-√(2t²-1), 0, 0)` on `τ₃ ≤ t ≤ τ₄`: `(1 + t²)/2`
  - `(1, 0, 0, 0)` on `τ₄ ≤ t ≤ 2`: `1`
  where `(τ₁..τ₆) ≈ (0.222004, 0.828427, 0.828909, 1, 1.012920, 1.099525)`.

---

## 2. Main Findings

### 2.1 Exact Disproof of Conjecture 3 (Absolute Slice Maximum)

Consider the exact rational point on `S³`:
```
a = (21/38, 21/38, 21/38, 11/38),   t = 27/100.
```
- **Unit sphere:** `3·21² + 11² = 1323 + 121 = 1444 = 38²`.
- **Chamber 14 strict sweep inequalities:** `a₁+a₂-a₃-a₄ = 10/38 = 5/19 < 27/100 < 16/19 = -a₁+a₂+a₃+a₄` (cross-multiplied: `500 < 513 < 1600`).
- **Exact slice volume (Irwin–Hall and `f₁₄^{(0,4)}`):**
  `vol(slice(a, 27/100)) = 369114732629 / 305613000000 ≈ 1.207784788700`.
- **Conjecture 3 `e1234` branch (`t ∈ [t₁, t₂]`):**
  `t³ - 2t² + 4/3 = 3621649 / 3000000 ≈ 1.207216333333`.
  Exact gap: **`+3474547 / 6112260000 ≈ +5.68455 × 10⁻⁴ > 0`**.
- **Conjecture 3 `2d_low` branch:**
  `(√(2-t²)-t)/(1-t²) ≈ 1.206126926692`.
  Verified without `sqrt` via `(v(1-t²)+t)² - (2-t²) = 39878708699021163084943564681 / 9339930576900000000000000000000 > 0`.

**Geometry of the missing branch:** Along the symmetric family `a = (x, x, x, y)`
with `3x² + y² = 1` inside Chamber 14 (`f₁₄ = [3(3x-t)² + y²]/(24 x³) - (x+y-t)³/(16 x³ y)`),
setting `u = y/x ∈ (0, 1]` and `s = t/x` gives the exact tangent derivative
`D_θ f₁₄ = (1 - u) Q(u, s) / (16 u² x)` where
`Q(u, s) = (3 + 3u - 6u² + 7u³ + u⁴) + (-9 - 9u + 3u² - 9u³)s + (9 + 9u + 3u²)s² - 3(1+u)s³`
(equivalently, with `z = 1 - s`, `Q(u, 1 - z) = 3(1+u)z³ + 3u²z² - 9u²(1-u)z + u³(u-2)`).
On the Chamber 14 walls, `Q(u, 1 - u) = 8u³(2u - 1)` and `Q(u, 1 + u) = -4u³(2u - 1)`.
The [interval proof](maximum/research/interval/VariableMaximum.lean) establishes that the branch beats both `e1234` and `2d_low` on the open interval
`t ∈ (t_a, 1/√13)` where:
- `t_a ≈ 0.25818523` (`u ≈ 0.62333378`, `y ≈ 0.338621`, crossing `e1234`),
- largest observed gap at `t₂ ≈ 0.27386145`: **`+8.04534 × 10⁻⁴`** at `(x, y) ≈ (0.553317, 0.285520)`,
- upper endpoint **exact algebraic tie:** `t_b = 1/√13 ≈ 0.27735010`,
  `a = (2, 2, 2, 1)/√13`, `f₁₄ = 2d_low = √13 / 3 ≈ 1.20185043` (wall `x - y = t`),
  exact slopes `∂_t f₁₄(t_b) = -13/16 < -26/45 = d/dt(2d_low)(t_b)`, and exact negative-definite
  Riemannian Hessian eigenvalues `λ₁ = -13√13/48 ≈ -0.97650347` (mult. 2) and
  `λ₂ = -√13/12 ≈ -0.30046261` (mult. 1),
- at `t = 0.27` the numerical stationary point has `(u ≈ 0.53567754)`, the Riemannian Hessian eigenvalues are
  `-0.85841424` (mult. 2) and `-0.22079768` (mult. 1).

### 2.2 Formula Verification & Appendix A.3.2 Erratum

Independent exact multivariate polynomial verification over `ℚ[a₁, a₂, a₃, a₄, t]`
using the Irwin–Hall / inclusion-exclusion identities:
```
f(a, t) = (1 / (48 a₁a₂a₃a₄))  ∑_{σ ∈ {±1}⁴} (∏σᵢ) max(0, ⟨σ, a⟩ - t)³
g(a, t) = 1 - (1 / (192 a₁a₂a₃a₄)) ∑_{σ ∈ {±1}⁴} (∏σᵢ) max(0, ⟨σ, a⟩ - t)⁴
```
Results:
- **Appendix A.3.1 (`f₁..f₁₄`):** **14 / 14 EXACT** polynomial matches with Table 7.
- **Table 7 chamber domains:** **14 / 14 EXACT** across all 14 realizable sign regions (proved via exact sign-implication elimination on the 64 sign combinations and checked against all 14 Table 6 region representatives).
- **Appendix A.3.2 (`g₁..g₁₄`):** After relabelling, all 14 polynomials are exact Irwin–Hall slab polynomials satisfying `∂g_k/∂t = f_k`, **but 10 of 14 labels are permuted** relative to Table 7 and Appendix A.3.1:
  - `paper g_k = true g_{π(k)}` with `π = (3 4 6 9 10)(7 8)(11 13 12)`
  - Explicit map: `1→1, 2→2, 3→4, 4→6, 5→5, 6→9, 7→8, 8→7, 9→10, 10→3, 11→13, 12→11, 13→12, 14→14`.
  - For example, paper `g₃` has `∂g₃/∂t = f₄ ≠ f₃`, and paper `g₁₀` is the corner simplex formula `1 - (a₁+a₂+a₃+a₄-t)⁴ / (192 a₁a₂a₃a₄)` belonging to Chamber 3.

---

## 3. Outward-Rounded Rust `i128`/`U256` B&B Verification

`cube4_bnb.rs` compiles cleanly with `rustc --edition 2021 -O -C overflow-checks=yes`
(zero warnings, zero floats in any deciding comparison or enclosure, strict `>` acceptance, binary tree identity `nodes + 1 == 2 * leaves` asserted on each initial segment,
singularity-free `C_k` / `g₄` recursion at `a₄=0, a₃=0, a₂=0`, exact Chamber 1 fast paths,
and exact analytic density lower bound near `(1, 0, 0, 0), t ≤ 1`).

| Run | Domain | `eps` | Nodes | `leaves_ok` | `leaves_infeas` | `leaves_viol` | Verdict |
|---|---|---:|---:|---:|---:|---:|---|
| `slice-min` | `S³_+ × [0, 2]` (`t > 1` trivial `≥ 0`) | `1/20` | `896,218` | `418,921` | `29,189` | `0` | **CERTIFIED** (`rc=0`) |
| `slice-max-outside-win` | `S³_+ × ([0, 0.256] ∪ [0.279, 1] ∪ [1.002, 2])` | `1/20` | `912,786` | `425,400` | `30,995` | `0` | **CERTIFIED** (`rc=0`) |
| `slab-min` | `S³_+ × [0, 2]` | `1/20` | `160,294` | `71,513` | `8,635` | `0` | **CERTIFIED** (`rc=0`) |
| `slab-max` | `S³_+ × [0, 2]` | `1/20` | `1,149,098` | `538,212` | `36,338` | `0` | **CERTIFIED** (`rc=0`) |
| `slice-max-t=0.27` | `S³_+ × {0.27}` | `1/2000` | `52,869` | `6,601` | `1,864` | `17,970` | **REFUTED/UNRESOLVED** (`rc=1`) |

Every certified run hits **all 14 chambers (`c1..c14`) and boundary walls** (see `bnb_results.log`).

The [phase table](maximum/research/programme/A.md) distinguishes exact
results from the intervals still open in this work. The tolerance checks
above do not establish exact extrema on those intervals.

At the upper endpoint, the two maximising orbits have different second
and fourth power-sum moments. The [moment calculation](maximum/research/programme/README.md)
gives the geometric reduction and the Lean check of the reduced integrals.
This comparison does not identify the global moment maximisers.

*Note on `min_gap=0.00000000` display in `slab-max`:* `cube4_bnb.rs` enforces strict integer
`gap > 0` in scale `V = 2³⁶` (`≈ 1.46×10⁻¹¹` per unit); the printed float is display-only
rounded to 8 decimal places.

---

## 4. Negative Controls (`controls.log`)

The five Python mutations, three standalone Rust sanity checks and one tightened-bound run all fail with nonzero exit code (`rc = 1`):
- `verify_formulas.py --control=bad-g-label` -> `rc=1`
- `verify_formulas.py --control=flipped-wall` -> `rc=1`
- `verify_formulas.py --control=tightened-opt` -> `rc=1`
- `verify_formulas.py --control=gap-zero` -> `rc=1`
- `verify_formulas.py --control=dropped-wall` -> `rc=1`
- `cube4_bnb --control=gap-zero` -> `rc=1`
- `cube4_bnb --control=flipped-ineq` -> `rc=1`
- `cube4_bnb --control=dropped-wall` -> `rc=1`
- `cube4_bnb --control=tightened-opt --obj=slice-min --depth=20` -> `rc=1`

Plus 4 kernel-refuted Lean 4 negative controls in `lean/TamperTest.lean` (`rc = 1`: off-sphere
witness, zero gap, tightened threshold, and point outside Chamber 14).

---

## 5. Files & Replay

- `verify_formulas.py` — pure-stdlib exact rational/polynomial verifier (`python3 -IBS`)
- `cube4_bnb.rs` — exact outward-rounded `i128`/`U256` Rust B&B prover (build in `/tmp/cube4_build/`)
- `lean/Spec.lean` — frozen pure-Std Lean 4 specification (zero Mathlib)
- `lean/Cert.lean` — exact integer witness & `decide`-checked arithmetic layer
- `lean/Bridge.lean` — `conj3_disproved : ExistsConj3Counterexample` (**0 axioms** on Lean 4 v4.36.0)
- `lean/Cube4Cert.lean` — thin compatibility re-export wrapper
- `lean/TamperTest.lean` — negative-control tamper tests (MUST fail compilation, `rc=1`)
- `paper/paper.tex` — main article
- `paper/ZENODO_METADATA.json` — clean Zenodo deposit metadata
- `paper/Makefile` — builds `/tmp/cube4_build/paper.pdf`
- `paper/check.sh` — replay verifying Python, controls, Lean 4.36.0 (required), tamper test, hygiene, and `SHA256SUMS`
- `bnb_results.log` — verbatim Rust B&B output across all 4 certified runs
- `controls.log` — recorded output of `verify_formulas.py` and all 9 failing controls
- `SHA256SUMS` — SHA-256 manifest of all files in this directory

```bash
bash paper/check.sh
mkdir -p /tmp/cube4_build
rustc --edition 2021 -O -C overflow-checks=yes cube4_bnb.rs -o /tmp/cube4_build/cube4_bnb
/tmp/cube4_build/cube4_bnb --obj=slice-min --eps=1/20 --depth=34
/tmp/cube4_build/cube4_bnb --obj=slice-max-no-bad --eps=1/20 --depth=34
/tmp/cube4_build/cube4_bnb --obj=slab-min --eps=1/20 --depth=28
/tmp/cube4_build/cube4_bnb --obj=slab-max --eps=1/20 --depth=28
sha256sum -c SHA256SUMS
```

No third-party archive code was extracted or executed; `arXiv:2603.25643v2`
HTML was inspected read-only in `/tmp/cube4_build/`. Zero binaries, `target/`, `.lake/`,
or `.pdf`/`.aux` artifacts are stored in the repository.

Lean checks the integer identities and inequalities for the witness. The paper supplies the geometric volume formula and its connection to the conjecture.

The Python verifier requires Python 3.10 or newer. It matches the independently expanded coefficients in `slab_labels.py` to all chamber polynomials before checking the permutation.

## Citation

Edgeley, David S. (2026). *A change of maximising direction for hyperplane sections of the four-cube* (version 2.1.0). Zenodo. [10.5281/zenodo.25467068](https://doi.org/10.5281/zenodo.25467068).

Previous edition · Edgeley, David S. (2026). *A change of maximising direction for hyperplane sections of the four-cube* (version 2.0.0). Zenodo. [10.5281/zenodo.25465704](https://doi.org/10.5281/zenodo.25465704).

Use the [concept DOI](https://doi.org/10.5281/zenodo.25462545) for the evolving project.

## Author and licensing

David S. Edgeley, Independent Researcher

[ORCID](https://orcid.org/0009-0005-9120-0802) · [Google Scholar](https://scholar.google.com/citations?user=j99-vIsAAAAJ&hl=en) · [GitHub](https://github.com/drdedge) · [Website](https://dave-edgeley.uk/)

The manuscript and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is licensed under MIT.

## Author contributions and AI declaration

David S. Edgeley directed the research, selected and refined the arguments, and takes responsibility for the results and the manuscript. Under his direction, generative AI tools contributed substantively to the mathematical arguments, manuscript drafting, Lean formalisation, verification code and pre-submission review. Automated review does not constitute independent human peer review.
