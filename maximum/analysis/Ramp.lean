import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

namespace Cube4Maximum
noncomputable section

def ramp (n : ℕ) (x : ℝ) := (max x 0)^n

theorem integrate_ramp (n : ℕ) (hn : 0 < n) (b t : ℝ) (hb : 0 < b) :
    (∫ x in (-1:ℝ)..1, ramp n (t+b*x)) =
      (ramp (n+1) (t+b) - ramp (n+1) (t-b))/(b*(n+1:ℝ)) := by
  let F := fun x : ℝ => ramp (n+1) (t+b*x)/(b*(n+1:ℝ))
  have hc : Continuous F := by unfold F ramp; fun_prop
  have hi : Continuous (fun x : ℝ => ramp n (t+b*x)) := by unfold ramp; fun_prop
  have hd (x : ℝ) : HasDerivWithinAt F (ramp n (t+b*x)) (Set.Ioi x) x := by
    rcases lt_or_ge (t+b*x) 0 with h | h
    · rw [show ramp n (t+b*x) = 0 by simp [ramp, max_eq_right h.le, hn.ne']]
      apply HasDerivAt.hasDerivWithinAt
      apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      have ha : Continuous (fun y : ℝ => t+b*y) := by fun_prop
      filter_upwards [ha.continuousAt.eventually (gt_mem_nhds h)] with y hy
      change t+b*y < 0 at hy
      simp [F, ramp, max_eq_right hy.le]
    · have hp := (((hasDerivAt_id' x).const_mul b).const_add t).pow (n+1)
      apply ((hp.div_const (b*(n+1:ℝ))).hasDerivWithinAt.congr_deriv ?_).congr
      · intro y hy
        have hz : 0 ≤ t+b*y := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (Set.mem_Ioi.mp hy).le hb.le) t)
        simp [F, ramp, max_eq_left hz]
      · simp [F, ramp, max_eq_left h]
      · simp [ramp, max_eq_left h]
        field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num) hc.continuousOn
    (fun x _ => hd x) (hi.intervalIntegrable _ _)]
  rw [sub_div]
  simp [F, sub_eq_add_neg]

#print axioms integrate_ramp
end
end Cube4Maximum
