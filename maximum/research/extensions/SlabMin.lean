import MinOrbit

namespace Cube4Maximum
open MeasureTheory Set

/-- Integrate section volumes in the doubled offset parameter. -/
noncomputable def slabAt (x : Vector4) (t : ℝ) := ∫ s in (0:ℝ)..t, volumeAt x s

@[simp] theorem slabAt_zero (x : Vector4) : slabAt x 0 = 0 := by simp [slabAt]

theorem volumeAt_antitone (x : Vector4) (hx : unitNormal x) :
    AntitoneOn (volumeAt x) (Ici 0) := by
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have ha : 0 < mag x 0 := by
    by_contra! h
    have hn := mag_unit x hx
    have hz : ∀ i, mag x i = 0 := by
      intro i
      fin_cases i <;> simp <;> linarith
    simp [hz] at hn
  intro s hs t _ hst
  rw [volumeAt_graph x t hx, volumeAt_graph x s hx]
  exact graphAt_mono _ _ _ _ _ _ ha (hd.trans (hcd.trans hbc)) (hd.trans hcd)
    hd hbc hcd hs hst

theorem volumeAt_intervalIntegrable (x : Vector4) (hx : unitNormal x) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (volumeAt x) volume 0 t := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact (volumeAt_antitone x hx).mono Icc_subset_Ici_self

/-- Strict comparison on the open interval suffices even when the endpoint ties. -/
theorem slab_minimum (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ Real.sqrt 2 - 1) :
    t ≤ slabAt x t ∧ (slabAt x t = t ↔ orbit x ![1,0,0,0]) := by
  have one : (∫ _ in (0:ℝ)..t, (1:ℝ)) = t := by simp
  by_cases h : orbit x ![1,0,0,0]
  · have he : slabAt x t = t := by
      refine Eq.trans (intervalIntegral.integral_congr ?_) one
      rw [uIcc_of_le ht.le]
      intro s hs
      exact (minimum_iff x s hx hs.1 (hs.2.trans hu)).mpr (.inl h)
    exact ⟨he.ge, iff_of_true he h⟩
  have hl (s : ℝ) (hs : s ∈ Ioc 0 t) : 1 ≤ volumeAt x s :=
    (minimum_first_interval s hs.1.le (hs.2.trans hu)).2 x hx
  have hs : t < slabAt x t := by
    refine one.symm.trans_lt ?_
    unfold slabAt
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      ht.le (intervalIntegrable_const (c := (1:ℝ))) (volumeAt_intervalIntegrable x hx ht.le)
      (ae_restrict_of_forall_mem measurableSet_Ioc hl) ?_
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 t) ?_)
    · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self]
      rw [Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.mpr ht
    · intro s hs
      have hu' := hs.2.trans_le hu
      exact (hl s (Ioo_subset_Ioc_self hs)).lt_of_ne fun he =>
        hu'.ne (((minimum_iff x s hx hs.1.le hu'.le).mp he.symm).resolve_left h).1
  exact ⟨hs.le, iff_of_false hs.ne' h⟩

#print axioms slab_minimum
end Cube4Maximum
