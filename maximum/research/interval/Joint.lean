import Offset
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Cube4Maximum
open Filter Topology

private noncomputable def rampSum (a b t : ℝ) : ℝ :=
  max (a+t+b) 0 - max (a+t-b) 0 - max (-a+t+b) 0 + max (-a+t-b) 0

private theorem joint_pos (a b c d t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun p : Quad × ℝ =>
      (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1,
        width p.1.1 p.1.2.1 (-p.2 + p.1.2.2.2*z + p.1.2.2.1*y))/(8*p.1.1)) ((a,b,c,d),t) := by
  let g := fun (p : Quad × ℝ) (z y : ℝ) =>
    rampSum p.1.1 p.1.2.1 (-p.2 + p.1.2.2.2*z + p.1.2.2.1*y)
  have h : Continuous (fun p => ∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, g p z y) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry g rampSum
    fun_prop
  have hA : Continuous (fun p : Quad × ℝ => p.1.1) := by fun_prop
  have hB : Continuous (fun p : Quad × ℝ => p.1.2.1) := by fun_prop
  have hD : Continuous (fun p : Quad × ℝ => 8*p.1.1) := by fun_prop
  refine ContinuousAt.div (f := fun p : Quad × ℝ =>
    ∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1,
      width p.1.1 p.1.2.1 (-p.2 + p.1.2.2.2*z + p.1.2.2.1*y)) ?_ hD.continuousAt
      (show (8:ℝ)*a ≠ 0 from mul_ne_zero (by norm_num) ha.ne')
  apply ((h.continuousAt (x := ((a,b,c,d),t))).div hB.continuousAt (show b ≠ 0 from hb.ne')).congr
  filter_upwards [(hA.continuousAt (x := ((a,b,c,d),t))).eventually (lt_mem_nhds ha),
    (hB.continuousAt (x := ((a,b,c,d),t))).eventually (lt_mem_nhds hb)] with p hp hq
  change 0 < p.1.1 at hp
  change 0 < p.1.2.1 at hq
  simp only [Pi.div_apply, width_eq _ _ _ hp hq, g, rampSum, intervalIntegral.integral_div]


private theorem axis_const (a b c d t : ℝ) (h : |t| + |b| + |c| + |d| < a) :
    graphAt a b c d t = (∫ _ in (-1:ℝ)..1, ∫ _ in (-1:ℝ)..1,
      ∫ _ in (-1:ℝ)..1, (1:ℝ))/(8*a) := by
  unfold graphAt width
  apply congrArg (fun r : ℝ => r / (8*a))
  apply intervalIntegral.integral_congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro y hy
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx hy hz
  apply ite_eq_left
  calc
    _ ≤ |-t+d*z+c*y| + |b*x| := abs_add_le _ _
    _ ≤ (|-t+d*z| + |c*y|) + |b*x| := by gcongr; exact abs_add_le _ _
    _ ≤ (|-t| + |d*z| + |c*y|) + |b*x| := by gcongr; exact abs_add_le _ _
    _ ≤ a := by
      simp only [abs_neg, abs_mul]
      linarith [mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg b),
        mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg c),
        mul_le_mul_of_nonneg_left (abs_le.mpr hz) (abs_nonneg d)]

theorem graphAt_joint (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (ht : 0 < t) (ht1 : t < 1) :
    ContinuousAt (fun p : Quad × ℝ =>
      graphAt p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) ((a,b,c,d),t) := by
  by_cases hb : 0 < b
  · exact joint_pos a b c d t (hb.trans_le hab) hb
  have eb : b = 0 := by linarith
  have ec : c = 0 := by linarith
  have ed : d = 0 := by linarith
  have ea : a = 1 := by rw [eb,ec,ed] at hn; nlinarith
  subst a b c d
  let g := fun p : Quad × ℝ => p.1.1 - (|p.2|+|p.1.2.1|+|p.1.2.2.1|+|p.1.2.2.2|)
  have hg : Continuous g := by unfold g; fun_prop
  have hp : 0 < g ((1,0,0,0),t) := by simp [g,abs_of_pos ht,ht1]
  let k := ∫ _ in (-1:ℝ)..1, ∫ _ in (-1:ℝ)..1, ∫ _ in (-1:ℝ)..1, (1:ℝ)
  have hk : ContinuousAt (fun p : Quad × ℝ => k / (8*p.1.1)) ((1,0,0,0),t) := by
    fun_prop (disch := norm_num)
  apply hk.congr
  filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hp)] with p h
  exact (axis_const _ _ _ _ _ (sub_pos.mp h)).symm

#print axioms graphAt_joint
end Cube4Maximum
