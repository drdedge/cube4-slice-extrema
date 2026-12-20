import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
namespace Cube4Maximum
noncomputable section

def width (a b t : ℝ) :=
  ∫ x in (-1:ℝ)..1, if |t+b*x| ≤ a then (1:ℝ) else 0

theorem width_eq (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    width a b t = (max (a+t+b) 0 - max (a+t-b) 0 -
      max (-a+t+b) 0 + max (-a+t-b) 0)/b := by
  have he : (fun x : ℝ => if |t+b*x| ≤ a then (1:ℝ) else 0) =
      (Icc ((-a-t)/b) ((a-t)/b)).indicator (fun _ => (1:ℝ)) := by
    funext x
    have h : |t+b*x| ≤ a ↔ x ∈ Icc ((-a-t)/b) ((a-t)/b) := by
      rw [abs_le, mem_Icc, div_le_iff₀ hb, le_div_iff₀ hb]
      grind
    simp only [indicator, h]
  unfold width
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    he, setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, setIntegral_const,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal', smul_eq_mul, mul_one,
    eq_div_iff hb.ne', max_mul_of_nonneg _ _ hb.le,
    sub_mul, min_mul_of_nonneg _ _ hb.le, max_mul_of_nonneg _ _ hb.le,
    div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne', one_mul, neg_one_mul, zero_mul]
  grind

#print axioms width_eq
end
end Cube4Maximum
