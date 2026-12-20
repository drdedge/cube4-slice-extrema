import GraphBox
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace Cube4Maximum
open MeasureTheory Set
open scoped Pointwise
set_option maxHeartbeats 1000000

private theorem blend {r u v m : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : |u| ≤ m) (hv : |v| ≤ m) : |(1-r)*v+r*u| ≤ m := by
  obtain ⟨lu,uu⟩ := abs_le.mp hu
  obtain ⟨lv,uv⟩ := abs_le.mp hv
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left lu hr, mul_le_mul_of_nonneg_left lv (sub_nonneg.mpr hr')]
  · linarith [mul_le_mul_of_nonneg_left uu hr, mul_le_mul_of_nonneg_left uv (sub_nonneg.mpr hr')]

/-- Contract the section at h towards the all-positive vertex.
The three free coordinates account for the cube of the scale factor. -/
theorem graphAt_interpolate (a b c d h s : ℝ) (ha : 0 < a)
    (hh : h < a+b+c+d) (hs : h ≤ s) (hu : s ≤ a+b+c+d) :
    ((a+b+c+d-s)/(a+b+c+d-h))^3 * graphAt a b c d h ≤ graphAt a b c d s := by
  let r := (a+b+c+d-s)/(a+b+c+d-h)
  have pos := sub_pos.mpr hh
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hu) pos.le
  have hr' : r ≤ 1 := (div_le_one pos).mpr (by linarith)
  have eq : r*(a+b+c+d-h) = a+b+c+d-s := div_mul_cancel₀ _ pos.ne'
  let q : Triple := (1-r,1-r,1-r)
  have sub : r • graphBox a b c d h ⊆ (fun p => q+p) ⁻¹' graphBox a b c d s := by
    rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz,ht⟩,rfl⟩
    have box (u : ℝ) (e : |u| ≤ 1) : |1-r+r*u| ≤ 1 := by
      simpa using blend hr hr' e (show |(1:ℝ)| ≤ 1 by simp)
    refine ⟨box x hx,box y hy,box z hz,?_⟩
    change |s-b*(1-r+r*x)-c*(1-r+r*y)-d*(1-r+r*z)| ≤ a
    rw [show s-b*(1-r+r*x)-c*(1-r+r*y)-d*(1-r+r*z) =
      (1-r)*a+r*(h-b*x-c*y-d*z) by linarith]
    exact blend hr hr' ht (abs_of_pos ha).le
  let : Measure.IsAddHaarMeasure (volume : Measure Triple) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    infer_instance
  have bound := measure_mono (μ := volume) sub
  rw [measure_preimage_add, Measure.addHaar_smul_of_nonneg _ hr,
    show Module.finrank ℝ Triple = 3 by simp [Triple,Module.finrank_prod],
    graphBox_volume _ _ _ _ _ ha, graphBox_volume _ _ _ _ _ ha,
    ← ENNReal.ofReal_mul (pow_nonneg hr 3), mul_left_comm (r^3),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (graphAt_nonneg _ _ _ _ _ ha.le))] at bound
  exact (mul_le_mul_iff_right₀ (show 0 < 8*a by positivity)).mp bound

#print axioms graphAt_interpolate
end Cube4Maximum
