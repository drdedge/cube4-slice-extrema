import Phase
import Bracket

namespace Cube4Maximum.IntervalA

theorem phase.bracket {τ : ℝ} (ph : phase τ) :
    2581852/10000000 < τ ∧ τ < 2581853/10000000 := by
  obtain ⟨lo,hi⟩ := bracket_transition
  have h : (2581853/10000000:ℝ) < 1 / Real.sqrt 13 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  constructor
  · obtain ⟨u,h1,h2,_,_,cmp,_⟩ := ph (2581852/10000000) (by norm_num)
      (lt_trans (by norm_num) h)
    exact lt_of_not_ge (fun he => (lo u ⟨h1.le,h2.le⟩).not_ge (cmp.mpr he))
  obtain ⟨u,h1,h2,hq,_,_,cmp⟩ := ph (2581853/10000000) (by norm_num) h
  have hr : 13*(2581853/10000000:ℝ)^2 < 1 := by norm_num
  obtain ⟨v,v1,v2,_,_,vq,best⟩ := branch_peak _ (by norm_num) hr
  have e : v = u := (q_anti _ (by norm_num) hr).injOn ⟨v1.le,v2.le⟩
    ⟨h1.le,h2.le⟩ (vq.trans hq.symm)
  subst v
  obtain ⟨w,hw,hw'⟩ := hi
  apply lt_of_not_ge
  intro he
  have hu := cmp.mpr he
  by_cases ew : w = u
  · subst w; exact hw'.not_ge hu
  exact hw'.not_ge ((best w hw ew).le.trans hu)

theorem phase.unique {τ σ : ℝ} (h : phase τ) (g : phase σ) : τ = σ := by
  have hh : (2581853/10000000:ℝ) < 1 / Real.sqrt 13 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  obtain ⟨l,r⟩ := h.bracket
  have ht := r.trans hh
  have hl : 129/500 ≤ τ := by linarith
  obtain ⟨u,h1,h2,eq,_,a,b⟩ := h τ hl ht
  obtain ⟨v,k1,k2,ev,_,c,d⟩ := g τ hl ht
  have hr : 13*τ^2 < 1 := by nlinarith
  have e : u = v := (q_anti _ hl hr).injOn ⟨h1.le,h2.le⟩ ⟨k1.le,k2.le⟩ (eq.trans ev.symm)
  subst v
  exact le_antisymm (d.mp (b.mpr le_rfl)) (c.mp (a.mpr le_rfl))

#print axioms phase.bracket
#print axioms phase.unique
end Cube4Maximum.IntervalA
