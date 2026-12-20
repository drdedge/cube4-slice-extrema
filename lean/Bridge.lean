import Spec
import Cert

/-!
# Cube4.Bridge — Proof Connecting Certified Witness to Frozen Spec

Pure Lean 4 Std (zero Mathlib, zero `sorry`/`admit`/`axiom`/`unsafe`/
`implemented_by`/`extern`/`partial`/`native_decide`).

Proves:
- `conj3_witness_cert : Conj3CounterexampleStatement wA1 wA2 wA3 wA4 wZ wT wTn wTd wVolNum wVolDen`
- `conj3_disproved : ExistsConj3Counterexample`
- `conj3_exact_gap : (wVolNum * e1234Den - e1234Num * wVolDen) * gapDen = gapNum * (wVolDen * e1234Den) ∧ gapNum > 0`
- `witness_ih_eq_closed_form : sliceNumIH wA1 wA2 wA3 wA4 wT = Cube4SliceVol14 wA1 wA4 wT`
-/

namespace Cube4.Bridge

open Cube4.Spec
open Cube4.Cert

/-- Concrete witness theorem directly instantiating `Cube4.Spec.Conj3CounterexampleStatement`. -/
theorem conj3_witness_cert :
    Conj3CounterexampleStatement wA1 wA2 wA3 wA4 wZ wT wTn wTd wVolNum wVolDen := by
  exact ⟨cert_on_unit_sphere,
         cert_ordered_pos,
         cert_bounds_pos,
         cert_t_scaling,
         cert_chamber14_strict,
         cert_vol_exact,
         cert_beats_e1234_strict,
         cert_beats_2d_low_strict⟩

/-- Main existential disproof of Conjecture 3 (`arXiv:2603.25643v2`). -/
theorem conj3_disproved : ExistsConj3Counterexample :=
  ⟨wA1, wA2, wA3, wA4, wZ, wT, wTn, wTd, wVolNum, wVolDen, conj3_witness_cert⟩

/-- Exact positive gap against Conjecture 3's `e1234` branch (`3474547 / 6112260000 > 0`). -/
theorem conj3_exact_gap :
    (wVolNum * e1234Den - e1234Num * wVolDen) * gapDen =
      gapNum * (wVolDen * e1234Den) ∧ gapNum > 0 :=
  ⟨cert_e1234_gap_exact, cert_gap_pos.1⟩

/-- Exact agreement between the 16-term Irwin–Hall sum and the closed-form
symmetric Chamber 14 formula at the witness. -/
theorem witness_ih_eq_closed_form :
    sliceNumIH wA1 wA2 wA3 wA4 wT = Cube4SliceVol14 wA1 wA4 wT :=
  cert_ih_eq_f14

end Cube4.Bridge
