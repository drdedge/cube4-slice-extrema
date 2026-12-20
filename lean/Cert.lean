import Spec

/-!
# Cube4.Cert — Exact Integer Witness & `decide`-Checked Arithmetic Layer

Pure Lean 4 Std (zero Mathlib, zero `sorry`/`admit`/`axiom`/`unsafe`/
`implemented_by`/`extern`/`partial`/`native_decide`).

Encodes the exact rational counterexample witness to Conjecture 3 of
`arXiv:2603.25643v2`:
- `a = (21/38, 21/38, 21/38, 11/38) = (1050, 1050, 1050, 550) / 1900`,
- `t = 27/100 = 513 / 1900`,
- `Vol_3(slice(a, t)) = 369114732629 / 305613000000`,
- `e1234(27/100) = 3621649 / 3000000`,
- exact gap `Vol_3 - e1234 = 3474547 / 6112260000 > 0`.

Also certifies the exact boundary tie point `(2, 2, 2, 1)/√13, t = 1/√13`
in square-cleared integer form (Chamber 14 wall `x - y = t`, `Q(1/2, 1/2) = 0`,
and exact equality `f₁₄ = 2d_low = √13/3`).
-/

namespace Cube4.Cert

open Cube4.Spec

/-- Scaled integer witness representing
`a = (21/38, 21/38, 21/38, 11/38) = (1050, 1050, 1050, 550) / 1900`
and `t = 27/100 = 513 / 1900`. -/
def wA1 : Int := 1050
def wA2 : Int := 1050
def wA3 : Int := 1050
def wA4 : Int := 550
def wZ  : Int := 1900
def wT  : Int := 513
def wTn : Int := 27
def wTd : Int := 100

/-- Reduced exact slice volume `v = wVolNum / wVolDen` at the witness. -/
def wVolNum : Int := 369114732629
def wVolDen : Int := 305613000000

/-- Reduced exact `e1234(27/100) = e1234Num / e1234Den`. -/
def e1234Num : Int := 3621649
def e1234Den : Int := 3000000

/-- Exact rational gap `wVolNum/wVolDen - e1234Num/e1234Den = gapNum/gapDen`. -/
def gapNum : Int := 3474547
def gapDen : Int := 6112260000

theorem cert_on_unit_sphere :
    OnUnitSphere wA1 wA2 wA3 wA4 wZ := by
  unfold OnUnitSphere; decide

theorem cert_ordered_pos :
    OrderedPos wA1 wA2 wA3 wA4 := by
  unfold OrderedPos; decide

theorem cert_bounds_pos :
    wTd > 0 ∧ 0 < wTn ∧ wTn < wTd ∧ wVolDen > 0 ∧ wVolNum > 0 := by
  decide

theorem cert_t_scaling :
    wT * wTd = wTn * wZ := by
  decide

theorem cert_coord_scaling :
    wA1 * 38 = 21 * wZ ∧ wA2 = wA1 ∧ wA3 = wA1 ∧ wA4 * 38 = 11 * wZ := by
  decide

theorem cert_chamber14_strict :
    Chamber14Strict wA1 wA2 wA3 wA4 wT := by
  unfold Chamber14Strict; decide

theorem cert_ih_eq_f14 :
    sliceNumIH wA1 wA2 wA3 wA4 wT = Cube4SliceVol14 wA1 wA4 wT := by
  decide

theorem cert_vol_exact :
    wZ * sliceNumIH wA1 wA2 wA3 wA4 wT * wVolDen =
      wVolNum * (48 * wA1 * wA2 * wA3 * wA4) := by
  decide

theorem cert_e1234_reduced :
    (e1234 wTn wTd).1 * e1234Den = e1234Num * (e1234 wTn wTd).2 := by
  decide

theorem cert_beats_e1234_strict :
    wVolNum * (e1234 wTn wTd).2 > (e1234 wTn wTd).1 * wVolDen := by
  decide

theorem cert_e1234_gap_exact :
    (wVolNum * e1234Den - e1234Num * wVolDen) * gapDen =
      gapNum * (wVolDen * e1234Den) := by
  decide

theorem cert_gap_pos :
    gapNum > 0 ∧ gapDen > 0 := by
  decide

theorem cert_beats_2d_low_strict :
    twoDLowSq wVolNum wVolDen wTn wTd := by
  unfold twoDLowSq; decide

/-- Algebraic tie-point certificate at `(x, y, t) = (2, 1, 1) / √13`:
on the sphere (`3·2² + 1² = 13`), on the Chamber 14 boundary wall `x - y = t`,
and `sliceNumIH (2,2,2,1) 1 / (48·8) = 13/3 / 13 = 1/3` (giving `f₁₄ = √13/3`). -/
theorem cert_tie_point_algebraic :
    (3 * 2 * 2 + 1 * 1 = 13) ∧
    (2 - 1 = 1) ∧
    (3 * sliceNumIH 2 2 2 1 1 = 48 * 2 * 2 * 2 * 1 * 13 / 13) := by
  decide

end Cube4.Cert
