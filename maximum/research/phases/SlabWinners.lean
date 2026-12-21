import SlabCross
import SlabEnvelope
import DiagSlabFinal

namespace Cube4Maximum.SlabPeak
set_option maxHeartbeats 1500000

/-- The slab maximum and all its equality cases for a pair and diagonal. -/
def result (t P : ℝ) (y : Vector4) : Prop :=
  (∃ z : Vector4, unitNormal z ∧ slabAt z t = max P (diag t)) ∧
  ∀ x : Vector4, unitNormal x →
    slabAt x t ≤ max P (diag t) ∧
    (slabAt x t = max P (diag t) ↔
      (diag t ≤ P ∧ orbit x y) ∨ (P ≤ diag t ∧ orbit x ![1/2,1/2,1/2,1/2]))

private theorem assemble (t a b : ℝ) (tp : 0 < t) (tu : t < 1)
    (ht : (5/29 ≤ t ∧ t ≤ 23/100) ∨ (82/100 ≤ t ∧ t ≤ Real.sqrt (9/10)))
    (ab : b ≤ a) (hb : 0 ≤ b) (n : a^2+b^2=1) (sum : a+b = Pair.peak t) :
    result t (Pair.tail t (Pair.peak t)) ![a,b,0,0] := by
  let P := Pair.tail t (Pair.peak t)
  let D : Vector4 := ![1/2,1/2,1/2,1/2]
  have nd : unitNormal D := by norm_num [unitNormal,D,Fin.sum_univ_four]
  have np : unitNormal ![a,b,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using n
  have ep : slabAt ![a,b,0,0] t = P := (Pair.envelope _ _ _ ab hb n tp tu).2.2.2.mpr sum
  have ed : slabAt D t = diag t := by
    have e : slabAt D t = ∫ z in (0:ℝ)..t, graphAt (1/2) (1/2) (1/2) (1/2) z := by
      apply intervalIntegral.integral_congr
      intro z _
      rw [volumeAt_graph D _ nd,mag_of_sorted D le_rfl le_rfl le_rfl (by norm_num [D])]
      rfl
    exact e.trans (slab_diagonal_value t tp.le tu.le)
  constructor
  · rcases le_total P (diag t) with h|h
    · exact ⟨D,nd,ed.trans (max_eq_right h).symm⟩
    · exact ⟨_,np,ep.trans (max_eq_left h).symm⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mag_sorted x
  have hn := mag_unit x hx
  let y : Vector4 := ![mag x 0,mag x 1,mag x 2,mag x 3]
  have ny : unitNormal y := by simpa [unitNormal,y,Fin.sum_univ_four] using hn
  have es : slabAt x t = slabAt y t := by
    apply intervalIntegral.integral_congr
    intro z _
    rw [volumeAt_graph _ _ hx,volumeAt_graph _ _ ny,mag_of_sorted y h₁ h₂ h₃ h₄]
    rfl
  have hp : P ≤ max P (diag t) := le_max_left _ _
  have hd : diag t ≤ max P (diag t) := le_max_right _ _
  have forward : slabAt x t ≤ max P (diag t) ∧ (slabAt x t = max P (diag t) →
      (diag t ≤ P ∧ orbit x ![a,b,0,0]) ∨ (P ≤ diag t ∧ orbit x D)) := by
    rw [es]
    unfold y
    rcases (h₄.trans h₃).eq_or_lt with hc|hc
    · have d : mag x 3 = 0 := by linarith
      have pos := h₄.trans (h₃.trans h₂)
      rw [← hc,d] at hn ⊢
      norm_num at hn
      obtain ⟨_,ub,_,eq⟩ := Pair.envelope _ _ t h₁ pos hn tp tu
      refine ⟨ub.trans hp,fun w => ?_⟩
      have l := le_antisymm ub (hp.trans w.ge)
      obtain ⟨u,v⟩ := Pair.sum_injective h₁ ab hn n ((eq.mp l).trans sum.symm)
      exact .inl ⟨hd.trans (w.ge.trans ub),(orbit_sorted_iff x a b 0 0 ab hb le_rfl le_rfl).mpr
        ⟨u,v,hc.symm,d⟩⟩
    rcases slab_envelope _ _ _ _ _ h₁ h₂ h₃ h₄ hc hn ht with h|⟨h,e⟩
    · exact ⟨h.le.trans hp,fun w => (h.not_ge (hp.trans w.ge)).elim⟩
    refine ⟨h.trans hd,fun w => ?_⟩
    have ad := e (le_antisymm h (hd.trans w.ge))
    have b' : mag x 1 = mag x 3 := by linarith
    have c' : mag x 2 = mag x 3 := by linarith
    rw [ad,b',c'] at hn
    have d : mag x 3 = 1/2 := by nlinarith
    exact .inr ⟨hp.trans (w.ge.trans h),
      (orbit_sorted_iff x (1/2) _ _ _ le_rfl le_rfl le_rfl (by norm_num)).mpr
        ⟨ad.trans d,b'.trans d,c'.trans d,d⟩⟩
  refine ⟨forward.1,forward.2,?_⟩
  have inv (z : Vector4) (hz : unitNormal z) (o : orbit x z) : slabAt x t = slabAt z t := by
    apply intervalIntegral.integral_congr
    intro u _
    rw [volumeAt_graph _ _ hx,volumeAt_graph _ _ hz,(orbit_iff x z).mp o]
  rintro (⟨h,o⟩|⟨h,o⟩)
  · exact (inv _ np o).trans (ep.trans (max_eq_left h).symm)
  · exact (inv D nd o).trans (ed.trans (max_eq_right h).symm)

theorem early_max (t : ℝ) (hl : 5/29 ≤ t) (hu : t ≤ 23/100) :
    result t (pair t) ![Real.sqrt 2/2,Real.sqrt 2/2,0,0] := by
  have tp : 0 < t := by linarith
  have tu : t < 1 := by linarith
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have le : Real.sqrt 2*t ≤ 1 := by nlinarith [show Real.sqrt 2 ≤ 2 by nlinarith]
  have s : Real.sqrt 2/2+Real.sqrt 2/2 = Pair.peak t := by
    rw [Pair.peak,min_eq_left ((le_div_iff₀ tp).mpr le)]
    ring
  have e := assemble t _ _ tp tu (.inl ⟨hl,hu⟩) le_rfl (by positivity) (by linarith) s
  rw [Pair.peak_value tp tu,ite_eq_left le] at e
  exact e

theorem late_max (t : ℝ) (hl : 82/100 ≤ t) (hu : t ≤ Real.sqrt (9/10)) :
    ∃ a b : ℝ, b ≤ a ∧ 0 ≤ b ∧ a+b = 1/t ∧ unitNormal ![a,b,0,0] ∧
      result t (moving t) ![a,b,0,0] := by
  have tp : 0 < t := by linarith
  have tu : t < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9/10)]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have gt : 1 < Real.sqrt 2*t := by
    nlinarith [show 14/10 < Real.sqrt 2 by nlinarith [Real.sqrt_nonneg 2]]
  obtain ⟨a,b,ab,hb,n,v⟩ := Pair.maximum_attained tp tu
  have s := (Pair.envelope a b t ab hb n tp tu).2.2.2.mp v
  have e := assemble t a b tp tu (.inr ⟨hl,hu⟩) ab hb n s
  rw [Pair.peak_value tp tu,ite_eq_right gt.not_ge] at e
  rw [Pair.peak,min_eq_right ((div_le_iff₀ tp).mpr gt.le)] at s
  exact ⟨a,b,ab,hb,s,by simpa [unitNormal,Fin.sum_univ_four] using n,e⟩

#print axioms early_max
#print axioms late_max
end Cube4Maximum.SlabPeak
