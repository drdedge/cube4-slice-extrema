import MinLink
import MinNear
import MinFinal
import Pair
import SlabVolume

namespace Cube4Maximum
open MeasureTheory intervalIntegral

private theorem slab_switch (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (ht : t = 2*(Real.sqrt 2-1)) (hp : 0 < t) (hu : t < 1) :
    t ≤ slabAt x t ∧ (slabAt x t = t ↔ orbit x ![1,0,0,0] ∨
      orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]) := by
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have e : slabAt x t = ∫ z in (0:ℝ)..t, graphAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) z :=
    integral_congr (fun z _ => volumeAt_graph x z hx)
  have es : slabAt x t = slabAt ![mag x 0,mag x 1,mag x 2,mag x 3] t := by
    have n : unitNormal ![mag x 0,mag x 1,mag x 2,mag x 3] := by
      simpa [unitNormal,Fin.sum_univ_four] using hn
    rw [e]
    apply integral_congr
    intro z _
    rw [volumeAt_graph _ _ n,mag_of_sorted ![mag x 0,mag x 1,mag x 2,mag x 3] hab hbc hcd hd]
    rfl
  rw [orbit_sorted_iff x 1 0 0 0 zero_le_one le_rfl le_rfl le_rfl,
    orbit_sorted_iff x (Real.sqrt 2/2) _ 0 0 le_rfl (by positivity) le_rfl le_rfl]
  rcases (hd.trans hcd).eq_or_lt with hc|hc
  · have ed : mag x 3 = 0 := by linarith
    have hb := hd.trans (hcd.trans hbc)
    rw [← hc,ed] at hn es
    norm_num at hn
    have p := Pair.envelope _ _ _ hab hb hn hp hu
    dsimp only at p
    rw [show Real.sqrt 2*t-t^2/2 = t by rw [ht]; ring, min_self] at p
    rw [es,p.2.2.1]
    refine ⟨p.1, ?_⟩
    constructor
    · rintro (⟨b,_⟩|⟨ab,_⟩)
      · exact .inl ⟨by nlinarith,b,hc.symm,ed⟩
      · have a : mag x 0 = Real.sqrt 2/2 := by
          rw [← ab] at hn
          nlinarith [Real.sqrt_nonneg 2]
        exact .inr ⟨a,ab.symm.trans a,hc.symm,ed⟩
    · rintro (⟨_,b,_⟩|⟨a,b,_⟩)
      · exact .inl ⟨b,le_rfl⟩
      · exact .inr ⟨a.trans b.symm,le_rfl⟩
  · suffices h : t < slabAt x t from
      ⟨h.le,iff_of_false h.ne' (by rintro (h|h) <;> exact hc.ne' h.2.2.1)⟩
    by_cases hw : t ≤ mag x 0-mag x 1-mag x 2-mag x 3 ∨
        (mag x 0-mag x 1+mag x 2+mag x 3 ≤ t ∧ t ≤ mag x 0+mag x 1-mag x 2-mag x 3)
    · rw [es]
      obtain ⟨lo,eq⟩ := min_near _ _ _ _ _ hab hbc hcd hd hn ht hw
      exact lo.lt_of_ne fun h => (eq h.symm).elim (hc.trans_le hbc).ne' (fun p => hc.ne' p.2.1)
    · push Not at hw
      rw [e]
      exact min_strict _ _ _ _ _ hab hbc hcd hd hn ht (by linarith [hw.1]) (by
        rcases lt_or_ge t (mag x 0-mag x 1+mag x 2+mag x 3) with h|h
        · exact .inl h
        · exact .inr (hw.2 h))

theorem first_slab_min (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (hp : 0 < t) (hu : t ≤ 2*(Real.sqrt 2-1)) :
    ENNReal.ofReal t ≤ volume (slabSet x t) ∧
    (volume (slabSet x t) = ENNReal.ofReal t ↔ orbit x ![1,0,0,0] ∨
      t = 2*(Real.sqrt 2-1) ∧ orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]) := by
  have h : 2*(Real.sqrt 2-1) < 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have e := slab_switch x hx rfl (hp.trans_le hu) h
  rw [volume_slab4 x t hx hp.le]
  apply ofReal_min_iff hp.le
  rcases hu.eq_or_lt with he|hl
  · subst t
    simpa only [true_and] using e
  · rw [iff_false_intro hl.ne, false_and, or_false]
    exact slab_min_from_endpoint x hx h e.1 hp hl

theorem first_slab_attained {t : ℝ} (hp : 0 < t) (hu : t ≤ 2*(Real.sqrt 2-1)) :
    ∃ x : Vector4, unitNormal x ∧ volume (slabSet x t) = ENNReal.ofReal t := by
  have hx : unitNormal ![1,0,0,0] := by norm_num [unitNormal,Fin.sum_univ_four]
  exact ⟨_,hx,(first_slab_min _ hx hp hu).2.mpr (.inl ((orbit_iff _ _).mpr rfl))⟩

#print axioms first_slab_min
#print axioms first_slab_attained
end Cube4Maximum
