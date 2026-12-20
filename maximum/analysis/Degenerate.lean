import Volume

namespace Cube4Maximum
noncomputable section
set_option maxHeartbeats 1200000

private theorem width_ramps (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    width a b (-27/100 + t) =
    (ramp 1 (a+b-27/100+t) - ramp 1 (a-b-27/100+t) -
     ramp 1 (-a+b-27/100+t) + ramp 1 (-a-b-27/100+t))/b := by
  rw [width_eq _ _ _ ha hb]
  simp only [ramp,pow_one]
  ring_nf

-- A free cube coordinate contributes unit length. Each missing normal
-- coordinate lowers the positive-part exponent by one.
theorem chart_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : a^2+b^2+c^2 = 1) :
    chartVolume a b c 0 =
      (ramp 2 (a+b+c-27/100) - ramp 2 (a+b-c-27/100) -
       ramp 2 (a-b+c-27/100) + ramp 2 (a-b-c-27/100) -
       ramp 2 (-a+b+c-27/100) + ramp 2 (-a+b-c-27/100) +
       ramp 2 (-a-b+c-27/100) - ramp 2 (-a-b-c-27/100))/(8*a*b*c) := by
  rw [chart_graph _ _ _ _ ha (by simpa using hn)]
  change (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, width a b (-27/100 + 0*z + c*y))/(8*a) = _
  simp only [zero_mul,add_zero,width_ramps a b _ ha hb,intervalIntegral.integral_const,
    smul_eq_mul]
  simp (disch := apply Continuous.intervalIntegrable; unfold ramp; fun_prop) only
    [intervalIntegral.integral_div,intervalIntegral.integral_sub,intervalIntegral.integral_add,
     integrate_ramp 1 (by decide) c _ hc]
  norm_num
  ring_nf

theorem chart_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hn : a^2+b^2 = 1) :
    chartVolume a b 0 0 =
      (ramp 1 (a+b-27/100) - ramp 1 (a-b-27/100) -
       ramp 1 (-a+b-27/100) + ramp 1 (-a-b-27/100))/(2*a*b) := by
  rw [chart_graph _ _ _ _ ha (by simpa using hn)]
  change (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, width a b (-27/100 + 0*z + 0*y))/(8*a) = _
  have h := width_ramps a b 0 ha hb
  simp only [add_zero] at h
  simp only [zero_mul,add_zero,h,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem chart_axis : chartVolume 1 0 0 0 = 1 := by
  rw [chart_graph _ _ _ _ (by norm_num) (by norm_num)]
  norm_num [graphValue,intervalIntegral.integral_const]

theorem chart_two_check : chartVolume (3/5) (4/5) 0 0 = 113/96 := by
  rw [chart_two _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num [ramp, max_def]

#print axioms chart_three
#print axioms chart_two
#print axioms chart_axis
#print axioms chart_two_check
end
end Cube4Maximum
