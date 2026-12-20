import TripleSection
import LateProduct
import Support
import MinOrbit

namespace Cube4Maximum
open MeasureTheory intervalIntegral
set_option maxHeartbeats 1200000

private theorem tiny_quad (r d : ℝ) :
    (∫ z in (-1:ℝ)..1, (r+d*z)^2) = 2*(r^2+d^2/3) := by
  let F := fun z => r^2*z+r*d*z^2+d^2*z^3/3
  have h (z : ℝ) : HasDerivAt F ((r+d*z)^2) z := by
    unfold F
    convert ((((hasDerivAt_id' z).const_mul (r^2)).add
      (((hasDerivAt_id' z).pow 2).const_mul (r*d))).add
      ((((hasDerivAt_id' z).pow 3).const_mul (d^2)).div_const 3)) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun z _ => h z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  ring

private theorem tiny_bound (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b)
    (hd : 0 ≤ d) (hs : d ≤ 67/1000) (n : a^2+b^2+c^2+d^2=1)
    (ht : 17/10 ≤ t) (h : t < a+b+c+d) :
    graphAt a b c d t ≤ 1/180 := by
  obtain ⟨cc,p⟩ := late_product a b c d t ab bc hd hs n ht h
  have hc : 0 < c := by linarith
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have sum : a+b+c ≤ 1733/1000 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg d]
  let f (z : ℝ) := ∫ y in (-1:ℝ)..1, width a b (-t+d*z+c*y)
  have cf : Continuous f := by
    unfold f
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    simp_rw [width_eq _ _ _ ha hb]
    fun_prop
  have bound (z : ℝ) (hz : z ∈ Set.Icc (-1:ℝ) 1) : 2*b*c*f z ≤ (33/1000+d*z)^2 := by
    have dz := mul_le_of_le_one_right hd hz.2
    have e := TripleSection.formula a b c (t-d*z) ha hb hc
    simp only [graphAt,zero_mul,add_zero,neg_sub,show d*z-t = -t+d*z by ring,
      intervalIntegral.integral_const,smul_eq_mul] at e
    change (1- -1)*f z/(8*a) = _ at e
    simp only [ramp, max_eq_right (show a+b-c-(t-d*z) ≤ 0 by linarith),
      max_eq_right (show a-b+c-(t-d*z) ≤ 0 by linarith),
      max_eq_right (show a-b-c-(t-d*z) ≤ 0 by linarith),
      max_eq_right (show -a+b+c-(t-d*z) ≤ 0 by linarith),
      max_eq_right (show -a+b-c-(t-d*z) ≤ 0 by linarith),
      max_eq_right (show -a-b+c-(t-d*z) ≤ 0 by linarith),
      max_eq_right (show -a-b-c-(t-d*z) ≤ 0 by linarith)] at e
    have m : max (a+b+c-(t-d*z)) 0 ^ 2 ≤ (33/1000+d*z)^2 := by
      rcases le_total (a+b+c-(t-d*z)) 0 with hl|hl
      · rw [max_eq_right hl,zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      rw [max_eq_left hl]
      exact pow_le_pow_left₀ hl (by linarith) 2
    field_simp at e
    linarith only [e,m]
  have i := integral_mono_on (μ := volume) (by norm_num : (-1:ℝ) ≤ 1)
    ((cf.const_mul (2*b*c)).intervalIntegrable _ _)
    (show IntervalIntegrable (fun z => (33/1000+d*z)^2) volume _ _ from
      Continuous.intervalIntegrable (by fun_prop) _ _) bound
  rw [intervalIntegral.integral_const_mul, tiny_quad] at i
  change (∫ z in (-1:ℝ)..1, f z)/(8*a) ≤ _
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*b*c by positivity)
  nlinarith only [i,p,pow_le_pow_left₀ hd hs 2]

theorem late_small (x : Vector4) (t : ℝ) (hx : unitNormal x) (ht : 17/10 ≤ t)
    (hu : t < Real.sqrt 3) (hd : mag x 3 ≤ 67/1000) :
    volumeAt x t < (2-t)^3/3 := by
  have u : t < 1733/1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hi : (1:ℝ)/180 < (2-t)^3/3 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 267/1000)
      (show 267/1000 ≤ 2-t by linarith) 3]
  refine lt_of_le_of_lt ?_ hi
  rcases le_or_gt (mag x 0 + mag x 1 + mag x 2 + mag x 3) t with h|h
  · have s : ∑ i, |x i| ≤ t := by
      rw [← Equiv.sum_comp (orderAbs x) (fun i => |x i|), Fin.sum_univ_four]
      exact h
    have z := (section_zero_iff x hx t (by linarith)).mpr s
    have v : volumeAt x t = 0 := by
      rw [← hausdorff_real x t hx]
      exact (congrArg ENNReal.toReal z).trans ENNReal.toReal_zero
    rw [v]
    norm_num
  obtain ⟨ab,bc,_,d⟩ := mag_sorted x
  rw [volumeAt_graph x t hx]
  exact tiny_bound _ _ _ _ _ ab bc d hd (mag_unit x hx) ht h

#print axioms late_small
end Cube4Maximum
