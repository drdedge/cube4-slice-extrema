import SwitchPair
import SwitchLower

namespace Cube4Maximum.Switch
open Floor Set
set_option maxHeartbeats 1800000

noncomputable def value (t : ℝ) :=
  if 101/100 ≤ t then min (pair t) (min (triple t) (diag t)) else pair t

private theorem bound (x : Vector4) (hx : unitNormal x) (t : ℝ)
    (ht : 2*(Real.sqrt 2-1) < t) (hu : t ≤ 11/10) :
    value t ≤ slabAt x t ∧ (slabAt x t = value t →
      (pair t = value t ∧ orbit x two) ∨
      (101/100 ≤ t ∧ triple t = value t ∧ orbit x three) ∨
      (101/100 ≤ t ∧ diag t = value t ∧ orbit x four)) := by
  obtain ⟨ab,bc,cd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have hp : value t ≤ pair t := by unfold value; split; exact min_le_left _ _; exact le_rfl
  have e : slabAt x t = slab (mag x 0) (mag x 1) (mag x 2) (mag x 3) t :=
    intervalIntegral.integral_congr (fun z _ => volumeAt_graph x z hx)
  rw [e]
  rcases (hd.trans cd).eq_or_lt with hc|hc
  · have d : mag x 3 = 0 := by linarith
    have hb := hd.trans (cd.trans bc)
    rw [← hc,d] at hn ⊢
    norm_num at hn
    have ny : unitNormal ![mag x 0,mag x 1,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using hn
    have es : slabAt ![mag x 0,mag x 1,0,0] t = slab (mag x 0) (mag x 1) 0 0 t := by
      apply intervalIntegral.integral_congr
      intro z _
      rw [volumeAt_graph _ _ ny,mag_of_sorted ![mag x 0,mag x 1,0,0] ab hb le_rfl le_rfl]
      rfl
    rw [← es]
    obtain ⟨l,w⟩ := pair_lower _ _ t ab hb hn ht hu
    refine ⟨hp.trans l,fun eq => ?_⟩
    have v := le_antisymm (eq.le.trans hp) l
    have a := w v
    rw [a] at hn
    have b : mag x 1 = Real.sqrt 2/2 := by
      nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    exact .inl ⟨v.symm.trans eq,(orbit_sorted_iff x _ _ 0 0 le_rfl (by positivity) le_rfl le_rfl).mpr
      ⟨a.trans b,b,hc.symm,d⟩⟩
  rcases lower _ _ _ _ t ab bc cd hd hc hn ht hu with h|⟨lo,h⟩
  · exact ⟨hp.trans h.le,fun eq => (h.not_ge (eq.le.trans hp)).elim⟩
  have vm : value t = min (pair t) (min (triple t) (diag t)) := by rw [value,ite_eq_left lo]
  rcases h with ⟨l,w⟩|⟨l,w⟩
  · have tl : value t ≤ triple t := by rw [vm]; exact (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨tl.trans l,fun eq => ?_⟩
    have win := le_antisymm (eq.le.trans tl) l
    obtain ⟨a,d⟩ := w win
    have b : mag x 1 = mag x 2 := by linarith
    rw [a,b,d] at hn
    have v : mag x 2 = Real.sqrt 3/3 := by
      nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    refine .inr (.inl ⟨lo,win.symm.trans eq,?_⟩)
    exact (orbit_sorted_iff x _ _ _ 0 le_rfl le_rfl (by positivity) le_rfl).mpr
      ⟨a.trans v,b.trans v,v,d⟩
  · have dl : value t ≤ diag t := by rw [vm]; exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨dl.trans l,fun eq => ?_⟩
    have win := le_antisymm (eq.le.trans dl) l
    have a := w win
    rw [a,show mag x 1 = mag x 3 by linarith,show mag x 2 = mag x 3 by linarith] at hn
    have v : mag x 3 = 1/2 := by nlinarith
    refine .inr (.inr ⟨lo,win.symm.trans eq,?_⟩)
    exact (orbit_sorted_iff x _ _ _ _ le_rfl le_rfl le_rfl (by norm_num : (0:ℝ) ≤ 1/2)).mpr
      ⟨a.trans v,by linarith,by linarith,v⟩

/-- The equal pair, triple and diagonal successively minimise the slab.
Both adjacent classes attain the minimum at each crossing. -/
theorem phase :
    ∃ u ∈ Ioo (10129201884/10000000000 : ℝ) (10129201885/10000000000),
    ∃ v ∈ Ioo (10995249689/10000000000 : ℝ) (10995249690/10000000000),
    ∀ t ∈ Ioc (2*(Real.sqrt 2-1)) (11/10),
      (∃ y : Vector4, unitNormal y ∧ slabAt y t = value t) ∧
      ∀ x : Vector4, unitNormal x →
        value t ≤ slabAt x t ∧
        (slabAt x t = value t ↔
          (t ≤ u ∧ orbit x two) ∨ (u ≤ t ∧ t ≤ v) ∧ orbit x three ∨ (v ≤ t ∧ orbit x four)) := by
  obtain ⟨u,hu,fp⟩ := pair_cross
  obtain ⟨v,hv,fd⟩ := triple_cross
  have uv : u ≤ v := by linarith [hu.2,hv.1]
  have lu : 101/100 ≤ u := by linarith [hu.1]
  refine ⟨u,hu,v,hv,?_⟩
  intro t ht
  have cmp : (pair t = value t ↔ t ≤ u) ∧
      (101/100 ≤ t ∧ triple t = value t ↔ u ≤ t ∧ t ≤ v) ∧
      (101/100 ≤ t ∧ diag t = value t ↔ v ≤ t) := by
    by_cases lo : 101/100 ≤ t
    · obtain ⟨p,q⟩ := fp t ⟨lo,ht.2⟩
      obtain ⟨r,s⟩ := fd t ⟨lo,ht.2⟩
      simp only [lo,true_and,value,ite_true]
      have pl : min (pair t) (min (triple t) (diag t)) ≤ pair t := min_le_left _ _
      have tl : min (pair t) (min (triple t) (diag t)) ≤ triple t :=
        (min_le_right _ _).trans (min_le_left _ _)
      have dl : min (pair t) (min (triple t) (diag t)) ≤ diag t :=
        (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨⟨fun h => p.mp (h.le.trans tl),fun h => ?_⟩,
        ⟨fun h => ⟨q.mp (h.le.trans pl),r.mp (h.le.trans dl)⟩,fun h => ?_⟩,
        ⟨fun h => s.mp (h.le.trans tl),fun h => ?_⟩⟩
      · exact le_antisymm (le_min le_rfl (le_min (p.mpr h)
          ((p.mpr h).trans (r.mpr (h.trans uv))))) pl
      · exact le_antisymm (le_min (q.mpr h.1) (le_min le_rfl (r.mpr h.2))) tl
      · exact le_antisymm (le_min ((s.mpr h).trans (q.mpr (uv.trans h)))
          (le_min (s.mpr h) le_rfl)) dl
    · have tu : t < u := lt_of_not_ge lo |>.trans_le lu
      simp [lo,value,tu.le,tu.not_ge,(tu.trans_le uv).not_ge]
  obtain ⟨p,q,r⟩ := cmp
  obtain ⟨n2,e2⟩ := pair_value t ht.1 ht.2
  have tri (lo : 101/100 ≤ t) : unitNormal three ∧ slabAt three t = triple t :=
    by
      have hi : t ≤ Real.sqrt 3 := by
        nlinarith [ht.2,Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      exact ⟨(late_triple t (by linarith) hi).1,triple_value t lo ht.2⟩
  constructor
  · rcases le_total t u with h|h
    · exact ⟨two,n2,e2.trans (p.mpr h)⟩
    rcases le_total t v with k|k
    · obtain ⟨n,e⟩ := tri (lu.trans h)
      exact ⟨three,n,e.trans (q.mpr ⟨h,k⟩).2⟩
    · obtain ⟨n,e⟩ := diag_value t (lu.trans h) ht.2
      exact ⟨four,n,e.trans (r.mpr k).2⟩
  intro x hx
  obtain ⟨lo,eq⟩ := bound x hx t ht.1 ht.2
  refine ⟨lo,?_,?_⟩
  · intro h
    rcases eq h with ⟨e,o⟩|⟨a,e,o⟩|⟨a,e,o⟩
    · exact .inl ⟨p.mp e,o⟩
    · exact .inr (.inl ⟨q.mp ⟨a,e⟩,o⟩)
    · exact .inr (.inr ⟨r.mp ⟨a,e⟩,o⟩)
  have inv (y : Vector4) (hy : unitNormal y) (o : orbit x y) : slabAt x t = slabAt y t := by
    apply intervalIntegral.integral_congr
    intro z _
    rw [volumeAt_graph _ _ hx,volumeAt_graph _ _ hy,(orbit_iff x y).mp o]
  rintro (⟨h,o⟩|⟨h,o⟩|⟨h,o⟩)
  · exact (inv two n2 o).trans (e2.trans (p.mpr h))
  · obtain ⟨a,b⟩ := q.mpr h
    obtain ⟨n,e⟩ := tri a
    exact (inv three n o).trans (e.trans b)
  · obtain ⟨a,b⟩ := r.mpr h
    obtain ⟨n,e⟩ := diag_value t a ht.2
    exact (inv four n o).trans (e.trans b)

#print axioms phase
end Cube4Maximum.Switch
