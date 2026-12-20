import Joint
import Mathlib.MeasureTheory.Integral.Prod

namespace Cube4Maximum
set_option maxHeartbeats 1200000
open MeasureTheory Set intervalIntegral

private theorem reflect (f : ℝ → ℝ) :
    (∫ x in (-1:ℝ)..1, f (-x)) = ∫ x in (-1:ℝ)..1, f x := by
  simp

theorem graphAt_neg (a b c d t : ℝ) :
    graphAt a b c d (-t) = graphAt a b c d t := by
  unfold graphAt width
  apply congrArg (fun x : ℝ => x / (8*a))
  rw [← reflect]
  apply integral_congr
  intro z _
  dsimp only
  rw [← reflect]
  apply integral_congr
  intro y _
  dsimp only
  rw [← reflect]
  apply integral_congr
  intro x _
  dsimp only
  rw [show - -t + d*(-z) + c*(-y) + b*(-x) = -(-t + d*z + c*y + b*x) by ring, abs_neg]

private theorem swap_continuous (f : ℝ → ℝ → ℝ) (a b c d : ℝ)
    (hf : Continuous f.uncurry) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem graphAt_continuous (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Continuous (graphAt a b c d) := by
  unfold graphAt
  apply Continuous.div_const
  apply continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  apply continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  simp_rw [width_eq _ _ _ ha hb]
  fun_prop

/-- Integrate the symmetric slab first in the offset, leaving two uniform coordinates. -/
theorem graphAt_integral (a b c d t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ s in (0:ℝ)..t, graphAt a b c d s) =
      (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1,
        ∫ s in (-t)..t, width a b (-s + d*z + c*y))/(16*a) := by
  have hw : Continuous (width a b) := by
    rw [show width a b = _ from funext (fun t => width_eq a b t ha hb)]
    fun_prop
  have h := graphAt_continuous a b c d ha hb
  have e : (∫ s in -t..t, graphAt a b c d s) = 2 * (∫ s in (0:ℝ)..t, graphAt a b c d s) := by
    rw [← integral_add_adjacent_intervals (h.intervalIntegrable (-t) 0)
      (h.intervalIntegrable 0 t), two_mul]
    apply congrArg (fun x : ℝ => x + (∫ s in (0:ℝ)..t, graphAt a b c d s))
    simpa only [graphAt_neg, neg_zero] using
      (integral_comp_neg (a := 0) (b := t) (graphAt a b c d)).symm
  rw [← mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num), ← e]
  unfold graphAt
  rw [intervalIntegral.integral_div]
  rw [swap_continuous _ (-t) t (-1) 1]
  · rw [show ∀ x : ℝ, 2 * (x / (16*a)) = x / (8*a) by intro x; ring]
    apply congrArg (fun x : ℝ => x / (8*a))
    apply integral_congr
    intro z _
    apply swap_continuous
    unfold Function.uncurry
    fun_prop
  · unfold Function.uncurry
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop

#print axioms graphAt_integral
end Cube4Maximum
