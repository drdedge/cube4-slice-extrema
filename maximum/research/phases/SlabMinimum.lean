import FirstSlab
import FloorFinal
import SwitchFinal

namespace Cube4Maximum.Switch
open MeasureTheory Set

noncomputable def minimum (t : ℝ) :=
  if t ≤ 2*(Real.sqrt 2-1) then t else if t ≤ 11/10 then value t else diag t

def minimiser (u v t : ℝ) (x : Vector4) : Prop :=
  t = 0 ∨ t = 2 ∨
  (t ≤ 2*(Real.sqrt 2-1) ∧ orbit x ![1,0,0,0]) ∨
  (2*(Real.sqrt 2-1) ≤ t ∧ t ≤ u ∧ orbit x two) ∨
  (u ≤ t ∧ t ≤ v ∧ orbit x three) ∨
  (v ≤ t ∧ orbit x four)

/-- The minimum four-cube slab volume and all minimisers, including the three
transition ties and both offsets where all directions tie. -/
theorem slab_minimum :
    ∃ u ∈ Ioo (10129201884/10000000000 : ℝ) (10129201885/10000000000),
    ∃ v ∈ Ioo (10995249689/10000000000 : ℝ) (10995249690/10000000000),
    ∀ t ∈ Icc (0 : ℝ) 2,
      (∃ y : Vector4, unitNormal y ∧ volume (slabSet y t) = ENNReal.ofReal (minimum t)) ∧
      ∀ x : Vector4, unitNormal x →
        ENNReal.ofReal (minimum t) ≤ volume (slabSet x t) ∧
        (volume (slabSet x t) = ENNReal.ofReal (minimum t) ↔ minimiser u v t x) := by
  obtain ⟨u,hu,v,hv,ext⟩ := phase
  refine ⟨u,hu,v,hv,?_⟩
  rintro t ⟨lo,hi⟩
  have axis : unitNormal ![1,0,0,0] := by norm_num [unitNormal,Fin.sum_univ_four]
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have first : 0 < 2*(Real.sqrt 2-1) := by nlinarith [Real.sqrt_nonneg 2]
  have last : 2*(Real.sqrt 2-1) < 1 := by nlinarith
  rcases lo.eq_or_lt with h|hp
  · subst t
    have z : minimum 0 = 0 := by simp [minimum,first.le]
    refine ⟨⟨_,axis,by rw [z,volume_slab_zero _ axis,ENNReal.ofReal_zero]⟩,fun x hx => ?_⟩
    simp [z,volume_slab_zero x hx,minimiser]
  rcases hi.eq_or_lt with h|ht
  · subst t
    have z : minimum 2 = 1 := by
      rw [minimum,ite_eq_right (by linarith),ite_eq_right (by norm_num),diag]
      norm_num
    refine ⟨⟨_,axis,by rw [z,(end_four _ axis).1,ENNReal.ofReal_one]⟩,fun x hx => ?_⟩
    simp [z,(end_four x hx).1,minimiser]
  rcases le_or_gt t (2*(Real.sqrt 2-1)) with h|h
  · rw [minimum,ite_eq_left h]
    refine ⟨first_slab_attained hp h,fun x hx => ?_⟩
    have tu : t < u := by linarith [hu.1]
    have tv : t < v := by linarith [hv.1]
    simpa [minimiser,h,hp.ne',ht.ne,tu.le,tu.not_ge,tv.not_ge,two,
      show 2*(Real.sqrt 2-1) ≤ t ↔ t = 2*(Real.sqrt 2-1) from
        ⟨fun q => h.antisymm q, fun q => q.ge⟩] using first_slab_min x hx hp h
  rw [minimum,ite_eq_right h.not_ge]
  rcases le_or_gt t (11/10) with m|m
  · rw [ite_eq_left m]
    obtain ⟨⟨y,hy,ey⟩,bound⟩ := ext t ⟨h,m⟩
    have pos : 0 ≤ value t := by
      rw [← ey]
      exact intervalIntegral.integral_nonneg hp.le (fun z _ => volumeAt_nonneg y z)
    refine ⟨⟨y,hy,by rw [volume_slab4 _ _ hy hp.le,ey]⟩,fun x hx => ?_⟩
    rw [volume_slab4 _ _ hx hp.le]
    apply ofReal_min_iff pos
    simpa [minimiser,h.not_ge,h.le,hp.ne',ht.ne,and_assoc] using bound x hx
  rw [ite_eq_right m.not_ge,diag]
  have ut : u < t := by linarith [hu.2]
  have vt : v < t := by linarith [hv.2]
  have win (x : Vector4) : minimiser u v t x ↔ orbit x four := by
    simp [minimiser,hp.ne',ht.ne,h.not_ge,ut.not_ge,vt.not_ge,vt.le]
  rcases le_total t (5/3) with k|k
  · refine ⟨mid_floor_attained t m.le k,fun x hx => ?_⟩
    rw [win]
    exact mid_floor_min x t hx m.le k
  · refine ⟨floor_slab_attained t k ht,fun x hx => ?_⟩
    rw [win]
    exact floor_slab_min x t hx k ht

#print axioms slab_minimum
end Cube4Maximum.Switch
