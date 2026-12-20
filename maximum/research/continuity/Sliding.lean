import Offset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Cube4Maximum
noncomputable section
open MeasureTheory intervalIntegral
set_option maxHeartbeats 1200000

private def slide (f : ℝ → ℝ) (b t : ℝ) := ∫ x in (-1:ℝ)..1, f (t+b*x)

private def Decreases (f : ℝ → ℝ) := ∀ s t, |s| ≤ |t| → f t ≤ f s

private theorem slide_dec (f : ℝ → ℝ) (hf : Continuous f) (h : Decreases f)
    (b : ℝ) (hb : 0 ≤ b) : Decreases (slide f b) := by
  have even (t : ℝ) : slide f b t = slide f b |t| := by
    rcases le_total 0 t with hp|hn
    · rw [abs_of_nonneg hp]
    rw [abs_of_nonpos hn]
    have e (x : ℝ) : f (t+b*x) = f (-t+b*(-x)) := by
      have eq : |t+b*x| = |-t+b*(-x)| := by rw [show -t+b*(-x) = -(t+b*x) by ring,abs_neg]
      exact le_antisymm (h _ _ eq.ge) (h _ _ eq.le)
    unfold slide
    simp_rw [e]
    simpa using (integral_comp_neg (a := -1) (b := 1) (fun x => f (-t+b*x)))
  intro s t st
  rw [even s,even t]
  unfold slide
  rcases hb.eq_or_lt with he | hp
  · subst b
    simp only [zero_mul,add_zero,intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h _ _ (by simpa using st)) (by norm_num)
  rw [integral_comp_add_mul f hp.ne',integral_comp_add_mul f hp.ne',smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_nonneg.mp
  rw [integral_interval_sub_interval_comm (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    ← integral_comp_add_right f,← integral_comp_add_right f]
  apply sub_nonneg.mpr
  apply integral_mono_on st
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro x hx
  have hx0 := (abs_nonneg s).trans hx.1
  apply h
  rw [abs_of_nonneg (show 0 ≤ x+b*1 by linarith),abs_le]
  constructor <;> linarith

private theorem slide_cont (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) :
    Continuous (slide f b) := by
  by_cases h : b = 0
  · unfold slide
    simp only [h,zero_mul,add_zero,intervalIntegral.integral_const,smul_eq_mul]
    fun_prop
  have cont : Continuous (fun y => ∫ x in (0:ℝ)..y, f x) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _)
      hf.continuousAt).continuousAt
  have eq (u v : ℝ) : (∫ x in u..v, f x) =
      (∫ x in (0:ℝ)..v, f x) - (∫ x in (0:ℝ)..u, f x) :=
    eq_sub_of_add_eq' (integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _))
  unfold slide
  simp only [integral_comp_add_mul f h]
  conv => arg 1; ext t; rhs; rw [eq]
  exact (continuous_const (y := b⁻¹)).smul ((cont.comp (by fun_prop : Continuous (fun t => t+b*1))).sub
    (cont.comp (by fun_prop : Continuous (fun t => t+b*(-1)))))

theorem graphAt_mono (a b c d s t : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hbc : c ≤ b) (hcd : d ≤ c) (hs : 0 ≤ s) (hst : s ≤ t) :
    graphAt a b c d t ≤ graphAt a b c d s := by
  unfold graphAt
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases hb.eq_or_lt with he|hp
  · have h0 : c = 0 := by linarith
    have h1 : d = 0 := by linarith
    simp only [width,← he,h0,h1,zero_mul,add_zero,abs_neg,abs_of_nonneg hs,
      abs_of_nonneg (hs.trans hst),intervalIntegral.integral_const,smul_eq_mul]
    split_ifs <;> linarith
  have hw : Continuous (width a b) := by
    rw [show width a b = _ from funext (fun t => width_eq a b t ha hp)]
    fun_prop
  have dec : Decreases (width a b) := by
    intro u v h
    have form (x : ℝ) : width a b x = min (2*min a b) (max (a+b-|x|) 0)/b := by
      rw [width_eq a b x ha hp,abs_eq_max_neg]
      congr 1
      grind
    rw [form u,form v,div_le_div_iff_of_pos_right hp]
    exact min_le_min le_rfl (max_le_max (by linarith) le_rfl)
  exact slide_dec _ (slide_cont _ hw c) (slide_dec _ hw dec c hc) d hd (-s) (-t)
    (by simpa [abs_of_nonneg hs,abs_of_nonneg (hs.trans hst)] using hst)

#print axioms graphAt_mono
end
end Cube4Maximum
