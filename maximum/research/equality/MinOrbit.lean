import Extrema
import MinClass

namespace Cube4Maximum
open MeasureTheory
set_option maxHeartbeats 1000000

theorem orbit_sorted_iff (x : Vector4) (a b c d : ℝ)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d) :
    orbit x ![a,b,c,d] ↔ mag x 0 = a ∧ mag x 1 = b ∧ mag x 2 = c ∧ mag x 3 = d := by
  rw [orbit_iff, mag_of_sorted ![a,b,c,d] hab hbc hcd hd]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃

theorem minimum_iff (x : Vector4) (t : ℝ) (hx : unitNormal x)
    (ht : 0 ≤ t) (hu : t ≤ Real.sqrt 2-1) :
    volumeAt x t = 1 ↔ orbit x ![1,0,0,0] ∨
      (t = Real.sqrt 2-1 ∧ orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]) := by
  obtain ⟨ab,bc,cd,d⟩ := mag_sorted x
  rw [volumeAt_graph x t hx, ordered_min_iff _ _ _ _ _ ab bc cd d (mag_unit x hx) ht hu,
    orbit_sorted_iff x 1 0 0 0 zero_le_one le_rfl le_rfl le_rfl,
    orbit_sorted_iff x (Real.sqrt 2/2) (Real.sqrt 2/2) 0 0 le_rfl (by positivity) le_rfl le_rfl]

theorem hausdorff_minimum_iff (x : Vector4) (t : ℝ) (hx : unitNormal x)
    (ht : 0 ≤ t) (hu : t ≤ Real.sqrt 2-1) :
    μHE[3] (cubeSection x t) = 1 ↔ orbit x ![1,0,0,0] ∨
      (t = Real.sqrt 2-1 ∧ orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]) := by
  rw [hausdorff_section x t hx, ← minimum_iff x t hx ht hu]
  exact ENNReal.ofReal_one ▸
    (ENNReal.ofReal_eq_ofReal_iff (volumeAt_nonneg x t) (zero_le_one : (0:ℝ) ≤ 1))

#print axioms minimum_iff
#print axioms hausdorff_minimum_iff
end Cube4Maximum
