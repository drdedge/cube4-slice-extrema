import EarlyCompare
import BridgePositive

namespace Cube4Maximum.Early

private theorem pair_lt {t : ℝ} (lo : 4/23 ≤ t) (hi : t ≤ 129/500) :
    pair t < diagonal t := by
  obtain ⟨u,_,hu,cmp⟩ := crossing
  have r := (cmp t ⟨by linarith,by linarith⟩).2
  exact lt_of_not_ge (fun h => (show u < t by linarith).not_ge (r.mp h))

theorem bridge (x : Vector4) (hx : unitNormal x) {t : ℝ} (lo : 4/23 ≤ t) (hi : t ≤ 129/500) :
    volumeAt x t ≤ diagonal t ∧ (volumeAt x t = diagonal t ↔ orbit x four) := by
  have ht : 0 < t := by linarith
  obtain ⟨nf,ef⟩ := (candidates t ht (by linarith)).2
  have back (h : orbit x four) : volumeAt x t = diagonal t := by
    rw [← ef,volumeAt_graph x t hx,volumeAt_graph four t nf,(orbit_iff _ _).mp h]
  obtain ⟨ab,bc,cd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  rcases (hd.trans cd).eq_or_lt with c|c
  · have d : mag x 3 = 0 := by linarith
    have hb := (hd.trans cd).trans bc
    rw [← c,d] at hn
    norm_num at hn
    have hpair : unitNormal ![mag x 0,mag x 1,0,0] := by
      simpa [unitNormal,Fin.sum_univ_four] using hn
    have s : volumeAt x t < diagonal t := by
      have up := (PairSection.low ab hb hn ht.le (by linarith)).2.1
      rw [volumeAt_graph _ t hpair,mag_of_sorted ![mag x 0,mag x 1,0,0] ab hb le_rfl le_rfl] at up
      rw [volumeAt_graph x t hx,← c,d]
      exact lt_of_le_of_lt up (pair_lt lo hi)
    exact ⟨s.le,⟨fun h => (s.ne h).elim,back⟩⟩
  · have b := bridge_closed t (bridge_positive t lo hi) _ _ _ _ ab bc cd hd c hn
    rw [← volumeAt_graph x t hx] at b
    unfold diagonal at back ⊢
    refine ⟨by linarith only [b,sq_nonneg (mag x 0-mag x 3)],⟨?_,back⟩⟩
    intro h
    have a : mag x 0 = mag x 3 := by nlinarith only [b,h]
    have e : mag x 0 = 1/2 := by
      rw [show mag x 1 = mag x 0 by linarith,show mag x 2 = mag x 0 by linarith,← a] at hn
      nlinarith
    exact (orbit_sorted_iff x (1/2) (1/2) (1/2) (1/2) le_rfl le_rfl le_rfl (by norm_num)).mpr
      ⟨e,by linarith,by linarith,by linarith⟩

theorem first_transition :
    ∃ u : ℝ, 125055/1000000 < u ∧ u < 125056/1000000 ∧
      ∀ t : ℝ, 0 < t → t ≤ 129/500 →
        (∃ y : Vector4, unitNormal y ∧ volumeAt y t = max (pair t) (diagonal t)) ∧
        ∀ x : Vector4, unitNormal x →
          volumeAt x t ≤ max (pair t) (diagonal t) ∧
          (volumeAt x t = max (pair t) (diagonal t) ↔
            (t ≤ u ∧ orbit x (two t)) ∨ (u ≤ t ∧ orbit x four)) := by
  obtain ⟨u,hl,hh,p⟩ := phase
  refine ⟨u,hl,hh,?_⟩
  intro t ht hu
  rcases le_total t (4/23) with lo|lo
  · exact p t ht lo
  have ut : u < t := by linarith
  rw [max_eq_right (pair_lt lo hu).le]
  refine ⟨⟨four,(candidates t ht (by linarith)).2⟩,?_⟩
  intro x hx
  simp only [ut.not_ge,ut.le,false_and,false_or,true_and]
  exact bridge x hx lo hu

#print axioms bridge
#print axioms first_transition
end Cube4Maximum.Early
