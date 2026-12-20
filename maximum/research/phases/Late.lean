import Deep
import Tiny

namespace Cube4Maximum

/-- The small fourth coordinate and the single-cap estimate overlap. -/
theorem late_max (x : Vector4) (t : ℝ) (hx : unitNormal x) (ht : 17/10 ≤ t)
    (hu : t < 2) : volumeAt x t ≤ (2-t)^3/3 ∧
    (volumeAt x t = (2-t)^3/3 ↔ orbit x ![1/2,1/2,1/2,1/2]) := by
  rcases le_or_gt (Real.sqrt 3) (t + mag x 3/2) with h|h
  · exact deep_cap_max x t hx h hu
  have bound : mag x 3 ≤ 67/1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have lt := late_small x t hx ht (by linarith [(mag_sorted x).2.2.2]) bound
  refine ⟨lt.le, iff_of_false lt.ne ?_⟩
  intro e
  have d := ((orbit_sorted_iff x (1/2) (1/2) (1/2) (1/2) le_rfl le_rfl le_rfl
    (by norm_num)).mp e).2.2.2
  linarith

#print axioms late_max
end Cube4Maximum
