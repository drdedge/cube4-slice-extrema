import Positive
import MaxZero
import MinOrbit

namespace Cube4Maximum
open MeasureTheory
set_option maxHeartbeats 1000000

private theorem upper_only (x : Vector4) (hx : unitNormal x)
    (he : volumeAt x (1/Real.sqrt 13) = Real.sqrt 13/3) :
    orbit x ![3/Real.sqrt 13,2/Real.sqrt 13,0,0] ∨
    orbit x ![2/Real.sqrt 13,2/Real.sqrt 13,2/Real.sqrt 13,1/Real.sqrt 13] := by
  obtain ⟨ab,bc,cd,d⟩ := mag_sorted x
  have hn := mag_unit x hx
  rw [volumeAt_graph x _ hx] at he
  rcases d.eq_or_lt with h | h
  · left
    apply (orbit_sorted_iff x (3/Real.sqrt 13) (2/Real.sqrt 13) 0 0
      (by gcongr; norm_num) (by positivity) le_rfl le_rfl).mpr
    rw [← h] at hn he
    obtain ⟨ea,eb,ec⟩ := ordered_max_zero _ _ _ ab bc (d.trans cd) hn he
    exact ⟨ea,eb,ec,h.symm⟩
  · right
    apply (orbit_sorted_iff x (2/Real.sqrt 13) (2/Real.sqrt 13) (2/Real.sqrt 13) (1/Real.sqrt 13) le_rfl le_rfl
      (by gcongr; norm_num) (by positivity)).mpr
    exact ordered_max_positive _ _ _ _ ⟨ab,bc,cd,d,hn⟩ he h

/-- Two inequivalent witnesses exhaust the two possible orbits. -/
theorem upper_iff (x : Vector4) (hx : unitNormal x) :
    volumeAt x (1/Real.sqrt 13) = Real.sqrt 13/3 ↔
    orbit x ![3/Real.sqrt 13,2/Real.sqrt 13,0,0] ∨
    orbit x ![2/Real.sqrt 13,2/Real.sqrt 13,2/Real.sqrt 13,1/Real.sqrt 13] := by
  refine ⟨upper_only x hx, ?_⟩
  intro h
  obtain ⟨y,z,hy,hz,ne,ey,ez⟩ := IntervalA.ties
  have oy := upper_only y hy ey
  have oz := upper_only z hz ez
  simp only [orbit_iff] at h ne oy oz
  have eq : mag x = mag y ∨ mag x = mag z := by grind
  rw [volumeAt_graph x _ hx]
  rcases eq with e | e
  · rw [e, ← volumeAt_graph y _ hy, ey]
  · rw [e, ← volumeAt_graph z _ hz, ez]

theorem hausdorff_upper_iff (x : Vector4) (hx : unitNormal x) :
    μHE[3] (cubeSection x (1/Real.sqrt 13)) = ENNReal.ofReal (Real.sqrt 13/3) ↔
    orbit x ![3/Real.sqrt 13,2/Real.sqrt 13,0,0] ∨
    orbit x ![2/Real.sqrt 13,2/Real.sqrt 13,2/Real.sqrt 13,1/Real.sqrt 13] := by
  rw [hausdorff_section x _ hx, ENNReal.ofReal_eq_ofReal_iff (volumeAt_nonneg x _) (by positivity),
    upper_iff x hx]

#print axioms upper_iff
#print axioms hausdorff_upper_iff
end Cube4Maximum
