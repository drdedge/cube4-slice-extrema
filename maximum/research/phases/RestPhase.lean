import RestCross
import RestFinal

namespace Cube4Maximum.RestMin
open Set

/-- Both changes of minimiser. The weak inequalities include both orbits at a tie. -/
theorem phase :
    ∃ u ∈ Ioo (16/25 : ℝ) (641/1000), ∃ v ∈ Ioo (814/1000 : ℝ) (815/1000),
    ∀ t ∈ Icc (16/25 : ℝ) 1,
      (∃ y : Vector4, unitNormal y ∧ volumeAt y t = value t) ∧
      ∀ x : Vector4, unitNormal x →
        value t ≤ volumeAt x t ∧
        (volumeAt x t = value t ↔
          (t ≤ u ∧ orbit x two) ∨ (u ≤ t ∧ t ≤ v) ∧ orbit x three ∨ (v ≤ t ∧ orbit x four)) := by
  obtain ⟨u,hu,fp⟩ := pair_cross
  obtain ⟨v,hv,fd⟩ := triple_cross
  have uv : u ≤ v := by linarith [hu.2,hv.1]
  refine ⟨u,hu,v,hv,?_⟩
  intro t ht
  obtain ⟨p,q⟩ := fp t ht
  obtain ⟨r,s⟩ := fd t ht
  have pl : value t ≤ pair t := min_le_left _ _
  have tl : value t ≤ triple t := (min_le_right _ _).trans (min_le_left _ _)
  have dl : value t ≤ diag t := (min_le_right _ _).trans (min_le_right _ _)
  have P : pair t = value t ↔ t ≤ u := by
    refine ⟨fun h => p.mp (h.le.trans tl),fun h => ?_⟩
    exact le_antisymm (le_min le_rfl (le_min (p.mpr h)
      ((p.mpr h).trans (r.mpr (h.trans uv))))) pl
  have T : triple t = value t ↔ u ≤ t ∧ t ≤ v := by
    refine ⟨fun h => ⟨q.mp (h.le.trans pl),r.mp (h.le.trans dl)⟩,fun h => ?_⟩
    exact le_antisymm (le_min (q.mpr h.1) (le_min le_rfl (r.mpr h.2))) tl
  have D : diag t = value t ↔ v ≤ t := by
    refine ⟨fun h => s.mp (h.le.trans tl),fun h => ?_⟩
    exact le_antisymm (le_min ((s.mpr h).trans (q.mpr (uv.trans h)))
      (le_min (s.mpr h) le_rfl)) dl
  obtain ⟨att,ext⟩ := minimum t ht.1 ht.2
  refine ⟨att,fun x hx => ?_⟩
  simpa only [winners,P,T,D] using ext x hx

#print axioms phase
end Cube4Maximum.RestMin
