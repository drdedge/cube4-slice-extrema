import Phase4
import SlabVolume
import SlabInt

namespace Cube4Maximum
open MeasureTheory Set intervalIntegral

/-- Once the section vanishes, monotonicity makes the whole remaining
slab integral zero. Thus the slab already fills the cube. -/
private theorem full_of_vanishing (x : Vector4) (hx : unitNormal x) (t : ℝ)
    (ht : 0 ≤ t) (h : volumeAt x t = 0) : ∑ i, |x i| ≤ t := by
  let u := max t (∑ i, |x i|)
  have tu : t ≤ u := le_max_left _ _
  have vu := (slab_full x u).mpr (le_max_right _ _)
  rw [volume_slab4 x u hx (ht.trans tu)] at vu
  have tail : (∫ s in t..u, volumeAt x s) = 0 := by
    rw [← integral_zero (a := t) (b := u)]
    apply integral_congr
    rw [uIcc_of_le tu]
    intro s hs
    have le := volumeAt_antitone x hx (show t ∈ Ici 0 from ht)
      (show s ∈ Ici 0 from ht.trans hs.1) hs.1
    exact (le.trans_eq h).antisymm (volumeAt_nonneg x s)
  have a := volumeAt_intervalIntegrable x hx ht
  have b := volumeAt_intervalIntegrable x hx (ht.trans tu)
  have eq := integral_add_adjacent_intervals a (a.symm.trans b)
  rw [tail, add_zero] at eq
  rw [← slab_full, volume_slab4 x t hx ht]
  unfold slabAt at *
  rwa [eq]

/-- At a supporting plane, continuity holds unless the section is a
facet. The strict condition t > 1 excludes exactly that exception. -/
theorem section_zero_iff (x : Vector4) (hx : unitNormal x) (t : ℝ) (ht : 1 < t) :
    μHE[3] (sectionSet x t) = 0 ↔ ∑ i, |x i| ≤ t := by
  constructor
  · intro hz
    apply full_of_vanishing x hx t (by linarith)
    rw [← hausdorff_real x t hx]
    change (μHE[3] (sectionSet x t)).toReal = 0
    rw [hz, ENNReal.toReal_zero]
  intro h
  have outside (s : ℝ) (hs : ∑ i, |x i| < s) : volumeAt x s = 0 := by
    rw [← hausdorff_real x s hx]
    change (μHE[3] (sectionSet x s)).toReal = 0
    rw [section_empty x s hs, measure_empty, ENNReal.toReal_zero]
  change μHE[3] (cubeSection x t) = 0
  rw [hausdorff_section x t hx]
  suffices volumeAt x t = 0 by rw [this, ENNReal.ofReal_zero]
  rcases h.lt_or_eq with lt | eq
  · exact outside _ lt
  obtain ⟨ab,bc,cd,d⟩ := mag_sorted x
  have hb : 0 < mag x 1 := by
    by_contra! z
    have e : ∑ i, mag x i = t := (Equiv.sum_comp (orderAbs x) (fun i => |x i|)).trans eq
    rw [Fin.sum_univ_four] at e
    nlinarith [mag_unit x hx,sq_nonneg (mag x 1),sq_nonneg (mag x 2),sq_nonneg (mag x 3)]
  have cont : Continuous (volumeAt x) := by
    rw [show volumeAt x = _ from funext (fun s => volumeAt_graph x s hx)]
    exact graphAt_continuous _ _ _ _ (hb.trans_le ab) hb
  have closed : IsClosed {s | volumeAt x s = 0} := isClosed_eq cont continuous_const
  have incl : Ioi t ⊆ {s | volumeAt x s = 0} := fun s hs => outside s (eq.trans_lt hs)
  apply closure_minimal incl closed
  rw [closure_Ioi]
  simp

#print axioms section_zero_iff
end Cube4Maximum
