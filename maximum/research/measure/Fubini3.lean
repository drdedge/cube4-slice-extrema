import Geometry
import Mathlib.MeasureTheory.Integral.Prod

namespace Cube4Maximum
open MeasureTheory Set

private theorem restrict_one (f : ℝ → ℝ) (h : ∀ x, ¬ |x| ≤ 1 → f x = 0) :
    (∫ x, f x) = ∫ x in (-1:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => h x (fun e => hx (abs_le.mp e)))).symm

theorem volume_triple (s : Set Triple) (hs : MeasurableSet s)
    (hb : ∀ p ∈ s, |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1) :
    volume s = ENNReal.ofReal (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1,
      ∫ x in (-1:ℝ)..1, s.indicator (fun _ => (1:ℝ)) (x,y,z)) := by
  have sub : s ⊆ Icc ((-1,-1,-1) : Triple) (1,1,1) := by
    intro p hp
    obtain ⟨hx,hy,hz⟩ := hb p hp
    obtain ⟨a,b⟩ := abs_le.mp hx
    obtain ⟨c,d⟩ := abs_le.mp hy
    obtain ⟨e,f⟩ := abs_le.mp hz
    exact ⟨⟨a,c,e⟩,b,d,f⟩
  have fin : volume s ≠ ⊤ := (lt_of_le_of_lt (measure_mono sub)
    isCompact_Icc.measure_lt_top).ne
  let f := s.indicator (fun _ => (1:ℝ))
  have hf : Integrable f (volume.prod (volume.prod volume)) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const fin)
  have eq : volume s = ENNReal.ofReal (∫ p, f p ∂volume.prod (volume.prod volume)) := by
    rw [show (∫ p, f p ∂volume.prod (volume.prod volume)) = volume.real s from
      integral_indicator_one (μ := volume) hs, Measure.real, ENNReal.ofReal_toReal fin]
  rw [eq, integral_prod_symm _ hf, integral_prod_symm _ hf.integral_prod_right]
  apply congrArg ENNReal.ofReal
  rw [restrict_one _ (by
    intro z hz
    have h (x y : ℝ) : f (x,y,z) = 0 :=
      indicator_of_notMem (fun e => hz (hb _ e).2.2) _
    simp [h])]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [restrict_one _ (by
    intro y hy
    have h (x : ℝ) : f (x,y,z) = 0 :=
      indicator_of_notMem (fun e => hy (hb _ e).2.1) _
    simp [h])]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  exact restrict_one _ (fun x hx => indicator_of_notMem (fun e => hx (hb (x,y,z) e).1) _)

#print axioms volume_triple
end Cube4Maximum
