import Deep
import Phase4
import SlabVolume

namespace Cube4Maximum
open MeasureTheory Set intervalIntegral

private theorem tail_volume (x : Vector4) (hx : unitNormal x) (t : ℝ) (ht : 0 ≤ t) :
    slabAt x t + (∫ s in t..2, volumeAt x s) = 1 := by
  have h := (end_four x hx).1
  rw [volume_slab4 x 2 hx (by norm_num)] at h
  have ht' := volumeAt_intervalIntegrable x hx ht
  have h2 := volumeAt_intervalIntegrable x hx (t := 2) (by norm_num)
  have nn : 0 ≤ slabAt x 2 :=
    integral_nonneg (by norm_num) fun s _ => volumeAt_nonneg x s
  unfold slabAt
  rw [integral_add_adjacent_intervals ht' (ht'.symm.trans h2)]
  change slabAt x 2 = 1
  simpa only [ENNReal.toReal_ofReal nn, ENNReal.toReal_one] using congrArg ENNReal.toReal h

private theorem cap_integral (t : ℝ) :
    (∫ s in t..2, (2-s)^3/3) = (2-t)^4/12 := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun s => -(2-s)^4/12)]
  · ring
  · intro s _
    convert ((((hasDerivAt_id' s).const_sub 2).pow 4).neg.div_const 12) using 1
    ring
  · exact (by fun_prop : Continuous (fun s : ℝ => (2-s)^3/3)).intervalIntegrable _ _

private theorem tail_minimum (x : Vector4) (t : ℝ) (hx : unitNormal x)
    (ht : 0 ≤ t) (hu : t < 2)
    (upper : ∀ s ∈ Ioo t 2, volumeAt x s ≤ (2-s)^3/3 ∧
      (volumeAt x s = (2-s)^3/3 ↔ orbit x ![1/2,1/2,1/2,1/2])) :
    1-(2-t)^4/12 ≤ slabAt x t ∧
      (slabAt x t = 1-(2-t)^4/12 ↔ orbit x ![1/2,1/2,1/2,1/2]) := by
  have tail := tail_volume x hx t ht
  have cap := cap_integral t
  have edge : volumeAt x 2 = 0 := by
    rw [← hausdorff_real x 2 hx]
    change (μHE[3] (sectionSet x 2)).toReal = 0
    rw [(end_four x hx).2, ENNReal.toReal_zero]
  have bound (s : ℝ) (hs : s ∈ Ioc t 2) : volumeAt x s ≤ (2-s)^3/3 := by
    rcases hs.2.eq_or_lt with rfl | h
    · simp [edge]
    exact (upper s ⟨hs.1,h⟩).1
  have hi := (volumeAt_intervalIntegrable x hx ht).symm.trans
    (volumeAt_intervalIntegrable x hx (t := 2) (by norm_num))
  have hc : IntervalIntegrable (fun s : ℝ => (2-s)^3/3) volume t 2 := (by fun_prop : Continuous (fun s : ℝ => (2-s)^3/3)).intervalIntegrable t 2
  by_cases h : orbit x ![1/2,1/2,1/2,1/2]
  · have he : (∫ s in t..2, volumeAt x s) = ∫ s in t..2, (2-s)^3/3 := by
      rw [integral_of_le hu.le, integral_of_le hu.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      rcases hs.2.eq_or_lt with rfl | h'
      · simp [edge]
      exact (upper s ⟨hs.1,h'⟩).2.mpr h
    have heq : slabAt x t = 1-(2-t)^4/12 := by linarith
    exact ⟨heq.ge, iff_of_true heq h⟩
  have strict : (∫ s in t..2, volumeAt x s) < ∫ s in t..2, (2-s)^3/3 := by
    refine integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hu.le hi hc
      (ae_restrict_of_forall_mem measurableSet_Ioc bound) ?_
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo t 2) ?_)
    · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self,
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)
    · intro s hs
      exact (upper s hs).1.lt_of_ne (fun eq => h ((upper s hs).2.mp eq))
  have lt : 1-(2-t)^4/12 < slabAt x t := by linarith
  exact ⟨lt.le, iff_of_false lt.ne' h⟩

/-- Integrating from the full cube reverses the section comparison.
Strictness is needed only on the open tail, so the left endpoint is included. -/
theorem deep_slab_min (x : Vector4) (t : ℝ) (hx : unitNormal x)
    (ht : Real.sqrt 3 ≤ t) (hu : t < 2) :
    ENNReal.ofReal (1-(2-t)^4/12) ≤ volume (slabSet x t) ∧
      (volume (slabSet x t) = ENNReal.ofReal (1-(2-t)^4/12) ↔
        orbit x ![1/2,1/2,1/2,1/2]) := by
  have ht0 := (Real.sqrt_nonneg _).trans ht
  have one : 1 ≤ t := (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 3)).trans ht
  have low : 0 ≤ 1-(2-t)^4/12 := by
    have h : (2-t)^4 ≤ 1^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  rw [volume_slab4 x t hx ht0]
  exact ofReal_min_iff low (tail_minimum x t hx ht0 hu
    (fun s hs => deep_max x s hx (ht.trans hs.1.le) hs.2))

theorem deep_slab_attained (t : ℝ) (ht : Real.sqrt 3 ≤ t) (hu : t < 2) :
    ∃ x : Vector4, unitNormal x ∧ volume (slabSet x t) = ENNReal.ofReal (1-(2-t)^4/12) := by
  let x : Vector4 := ![1/2,1/2,1/2,1/2]
  have hx : unitNormal x := by norm_num [unitNormal, x, Fin.sum_univ_succ]
  exact ⟨x,hx,(deep_slab_min x t hx ht hu).2.mpr ((orbit_iff _ _).mpr rfl)⟩

#print axioms deep_slab_min
#print axioms deep_slab_attained
end Cube4Maximum
