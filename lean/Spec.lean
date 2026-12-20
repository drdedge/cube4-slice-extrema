/-!
# Cube4.Spec — Frozen Specification Layer (Pure Lean 4 Std, Zero Mathlib)

Minimal trusted computing base (TCB) defining:
1. Exact Irwin–Hall / inclusion–exclusion slice-volume numerator `sliceNumIH`
   for the centered unit 4-cube `B_∞^4 = [-1/2, 1/2]^4` cut by `{⟨a, x⟩ = t/2}`.
2. Closed-form symmetric Chamber 14 slice-volume numerator `Cube4SliceVol14`.
3. Conjecture 3 (`arXiv:2603.25643v2`) candidate upper branches:
   - `e1234(t) = t³ - 2t² + 4/3`,
   - `twoDLowSq(t)` exact square-cleared comparison against `(√(2 - t²) - t)/(1 - t²)`.
4. Strict Chamber 14 interior membership `Chamber14Strict` and the formal
   refutation proposition `Conj3CounterexampleStatement`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
zero `extern`, zero `partial`, zero `native_decide`.
-/

namespace Cube4.Spec

/-- Positive part cubed: `max(0, x)^3`. -/
def posCube (x : Int) : Int :=
  if x > 0 then x * x * x else 0

/-- Exact Irwin–Hall inclusion–exclusion numerator over all 16 sign vectors
`σ ∈ {±1}⁴`:
`sliceNumIH a1 a2 a3 a4 t = ∑_{σ ∈ {±1}⁴} (∏ σᵢ) max(0, ⟨σ, a⟩ - t)³`.
For `a = A / Z` on `S³` and `t = T / Z` with `Aᵢ > 0`, the exact 3-volume of
`[-1/2, 1/2]⁴ ∩ {⟨a, x⟩ = t/2}` is `Z * sliceNumIH A1 A2 A3 A4 T / (48 * A1 * A2 * A3 * A4)`. -/
def sliceNumIH (a1 a2 a3 a4 t : Int) : Int :=
    posCube ( a1 + a2 + a3 + a4 - t)
  - posCube ( a1 + a2 + a3 - a4 - t)
  - posCube ( a1 + a2 - a3 + a4 - t)
  - posCube ( a1 - a2 + a3 + a4 - t)
  - posCube (-a1 + a2 + a3 + a4 - t)
  + posCube ( a1 + a2 - a3 - a4 - t)
  + posCube ( a1 - a2 + a3 - a4 - t)
  + posCube ( a1 - a2 - a3 + a4 - t)
  + posCube (-a1 + a2 + a3 - a4 - t)
  + posCube (-a1 + a2 - a3 + a4 - t)
  + posCube (-a1 - a2 + a3 + a4 - t)
  - posCube ( a1 - a2 - a3 - a4 - t)
  - posCube (-a1 + a2 - a3 - a4 - t)
  - posCube (-a1 - a2 + a3 - a4 - t)
  - posCube (-a1 - a2 - a3 + a4 - t)
  + posCube (-a1 - a2 - a3 - a4 - t)

/-- Closed-form Chamber 14 numerator along the symmetric family `(x, x, x, y)`:
`((3x + y - t)³ - (3x - y - t)³ - 3(x + y - t)³)`. -/
def Cube4SliceVol14 (x y t : Int) : Int :=
  posCube (3 * x + y - t) - posCube (3 * x - y - t) - 3 * posCube (x + y - t)

/-- Exact unit-sphere predicate for `a = (a1, a2, a3, a4) / z ∈ S³`. -/
def OnUnitSphere (a1 a2 a3 a4 z : Int) : Prop :=
  z > 0 ∧ a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 = z * z

/-- Positive non-increasing coordinate ordering `a1 ≥ a2 ≥ a3 ≥ a4 > 0`. -/
def OrderedPos (a1 a2 a3 a4 : Int) : Prop :=
  a1 ≥ a2 ∧ a2 ≥ a3 ∧ a3 ≥ a4 ∧ a4 > 0

/-- Strict interior membership in Chamber 14 (Table 7 of `arXiv:2603.25643v2`):
`a₁ + a₂ - a₃ - a₄ < t < -a₁ + a₂ + a₃ + a₄`. -/
def Chamber14Strict (a1 a2 a3 a4 t : Int) : Prop :=
  a1 + a2 - a3 - a4 < t ∧ t < -a1 + a2 + a3 + a4

/-- Exact rational numerator and denominator of Conjecture 3's `e1234` branch
`t³ - 2t² + 4/3` at `t = tn / td`. -/
def e1234 (tn td : Int) : Int × Int :=
  (3 * tn * tn * tn - 6 * tn * tn * td + 4 * td * td * td, 3 * td * td * td)

/-- Exact square-cleared strict dominance predicate over Conjecture 3's
`2d_low(t) = (√(2 - t²) - t) / (1 - t²)` branch at `v = vn / vd`, `t = tn / td`.
For `0 < tn < td` and `vn, vd > 0`, `v > (√(2 - t²) - t) / (1 - t²)` iff
`(v (1 - t²) + t)² > 2 - t²`, which clears denominators to:
`(vn (td² - tn²) + tn · td · vd)² > (2 td² - tn²) · vd² · td²`. -/
def twoDLowSq (vn vd tn td : Int) : Prop :=
  let d2 := td * td - tn * tn
  let lhs := vn * d2 + tn * td * vd
  let rhsNum := 2 * td * td - tn * tn
  lhs * lhs > rhsNum * (vd * vd) * (td * td)

/-- Complete statement that `(a1, a2, a3, a4) / z ∈ S³` at slice offset
`tScaled / z = tn / td` strictly refutes Conjecture 3's claimed global maximum
(both `e1234` and `2d_low` branches) using strict `>` acceptance. -/
def Conj3CounterexampleStatement
    (a1 a2 a3 a4 z tScaled tn td vn vd : Int) : Prop :=
  OnUnitSphere a1 a2 a3 a4 z ∧
  OrderedPos a1 a2 a3 a4 ∧
  (td > 0 ∧ 0 < tn ∧ tn < td ∧ vd > 0 ∧ vn > 0) ∧
  (tScaled * td = tn * z) ∧
  Chamber14Strict a1 a2 a3 a4 tScaled ∧
  (z * sliceNumIH a1 a2 a3 a4 tScaled * vd = vn * (48 * a1 * a2 * a3 * a4)) ∧
  (vn * (e1234 tn td).2 > (e1234 tn td).1 * vd) ∧
  twoDLowSq vn vd tn td

/-- Existential disproof statement: there exists an exact rational point on `S³`
strictly inside Chamber 14 whose Irwin–Hall slice volume strictly exceeds both
low-`t` upper-bound branches of Conjecture 3. -/
def ExistsConj3Counterexample : Prop :=
  ∃ a1 a2 a3 a4 z tScaled tn td vn vd : Int,
    Conj3CounterexampleStatement a1 a2 a3 a4 z tScaled tn td vn vd

end Cube4.Spec
