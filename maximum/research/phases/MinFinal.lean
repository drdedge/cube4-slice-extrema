import SlabNear

namespace Cube4Maximum
open intervalIntegral

/-- A lower bound at a single offset propagates strictly to all smaller
positive offsets off the axes. The initial strict gain cannot be cancelled
without a permanent deficit in the section density. -/
theorem slab_min_from_endpoint (x : Vector4) (hx : unitNormal x) {u t : ℝ}
    (hu : u < 1) (hend : u ≤ slabAt x u) (ht : 0 < t) (hlt : t < u) :
    t ≤ slabAt x t ∧ (slabAt x t = t ↔ orbit x ![1,0,0,0]) := by
  by_cases h : orbit x ![1,0,0,0]
  · have e : slabAt x t = t := by
      obtain ⟨a,b,c,d⟩ := (orbit_sorted_iff x 1 0 0 0 zero_le_one le_rfl le_rfl le_rfl).mp h
      have n : unitNormal ![(1:ℝ),0,0,0] := by norm_num [unitNormal,Fin.sum_univ_four]
      have e := slab_plateau 1 0 0 0 t zero_le_one le_rfl le_rfl le_rfl (by norm_num)
        ht.le (by linarith)
      rw [div_one] at e
      refine Eq.trans (integral_congr ?_) e
      intro z _
      rw [volumeAt_graph _ _ hx,volumeAt_graph _ _ n,a,b,c,d,
        mag_of_sorted ![1,0,0,0] zero_le_one le_rfl le_rfl le_rfl]
      rfl
    exact ⟨e.ge,iff_of_true e h⟩
  have strict : t < slabAt x t := by
    have hi := volumeAt_intervalIntegrable x hx ht.le
    have mono := volumeAt_antitone x hx
    rcases lt_or_ge (volumeAt x t) 1 with hl|hl
    · have hj := volumeAt_intervalIntegrable x hx (ht.trans hlt).le
      have hk := hi.symm.trans hj
      have ub := integral_mono_on hlt.le hk (intervalIntegrable_const (c := volumeAt x t))
        (fun z hz => mono ht.le (ht.le.trans hz.1) hz.1)
      rw [integral_const,smul_eq_mul] at ub
      unfold slabAt at hend ⊢
      rw [← integral_add_adjacent_intervals hi hk] at hend
      nlinarith
    · let r := min t (Real.sqrt 2 - 1)
      have hr : 0 < r := lt_min ht (sub_pos.mpr (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]))
      have rt : r ≤ t := min_le_left _ _
      obtain ⟨lb,eq⟩ := slab_minimum x hx hr (min_le_right _ _)
      have gain := lb.lt_of_ne (Ne.symm (mt eq.mp h))
      have hj := volumeAt_intervalIntegrable x hx hr.le
      have hk := hj.symm.trans hi
      have tail := integral_mono_on rt (intervalIntegrable_const (c := (1:ℝ))) hk
        (fun z hz => hl.trans (mono (hr.le.trans hz.1) ht.le hz.2))
      rw [integral_const,smul_eq_mul,mul_one] at tail
      unfold slabAt at gain ⊢
      rw [← integral_add_adjacent_intervals hj hk]
      linarith
  exact ⟨strict.le,iff_of_false strict.ne' h⟩

#print axioms slab_min_from_endpoint
end Cube4Maximum
