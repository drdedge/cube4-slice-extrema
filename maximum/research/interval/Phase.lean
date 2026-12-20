import Envelope

namespace Cube4Maximum.IntervalA
open Set

/-- The two equalities at the transition are global, including all coordinate
faces. Below it only the diagonal wins, above it only the interior root wins. -/
def phase (τ : ℝ) : Prop :=
  ∀ t : ℝ, 129/500 ≤ t → t < 1 / Real.sqrt 13 →
    ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧ Q u (branchS t u) = 0 ∧
      classification t u ∧
      (branchVolume t 1 ≤ branchVolume t u ↔ τ ≤ t) ∧
      (branchVolume t u ≤ branchVolume t 1 ↔ t ≤ τ)

theorem phase_of_reduction
    (reduce : ∀ t : ℝ, 129/500 ≤ t → 13*t^2 < 1 →
      ∀ x ∈ orderedSphere, (∀ y ∈ orderedSphere, score t y ≤ score t x) →
      ∃ v : ℝ, 1/2 < v ∧ v ≤ 1 ∧ score t x = branchVolume t v ∧ pack x = optimalNormal v) :
    ∃ τ : ℝ, 129/500 < τ ∧ τ < 27/100 ∧ phase τ := by
  obtain ⟨τ,hτ,hτ',⟨w,hw,ew⟩,below,lo,hi⟩ := diagonal_cross
  refine ⟨τ,hτ,hτ',?_⟩
  intro t hl hr
  have ht : 0 < t := by linarith
  have h := (lt_div_iff₀ (by positivity)).mp hr
  have hh : 13*t^2 < 1 := by
    have sq := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)] at sq
    linarith
  have inT : t ∈ Icc (129/500:ℝ) (139/500) := ⟨hl,by nlinarith⟩
  obtain ⟨u,hu,eq,cls,best⟩ := envelope t hl hh (reduce t hl hh)
  obtain ⟨v,v1,v2,ev⟩ := q_root t hl hh
  have e : v = u := (q_anti t hl hh).injOn ⟨v1.le,v2.le⟩ hu (ev.trans eq.symm)
  subst v
  refine ⟨u,v1,v2,eq,cls,?_⟩
  rcases lt_trichotomy t τ with lt|rfl|gt
  · have l := lo t inT lt u hu
    exact ⟨iff_of_false l.not_ge lt.not_ge, iff_of_true l.le lt.le⟩
  · have e' : branchVolume t 1 ≤ branchVolume t u := ew.symm.le.trans (best w hw)
    exact ⟨iff_of_true e' le_rfl,iff_of_true (below u hu) le_rfl⟩
  · obtain ⟨v,hv,lv⟩ := hi t inT gt
    have g := lv.trans_le (best v hv)
    exact ⟨iff_of_true g.le gt.le,iff_of_false g.not_ge gt.not_ge⟩

theorem phase.wins_above {τ : ℝ} (ph : phase τ) (hτ : 129/500 < τ)
    (t : ℝ) (hl : τ < t) (hr : t < 1 / Real.sqrt 13) :
    ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧ Q u (branchS t u) = 0 ∧
      unitNormal (optimalNormal u) ∧ volumeAt (optimalNormal u) t = branchVolume t u ∧
      ∀ x : Vector4, unitNormal x → volumeAt x t ≤ branchVolume t u ∧
        (volumeAt x t = branchVolume t u ↔ orbit x (optimalNormal u)) := by
  obtain ⟨u,h1,h2,hq,⟨nu,_,vu,_,hm⟩,l,r⟩ := ph t (hτ.trans hl).le hr
  have le := l.mpr hl.le
  have ne := mt r.mp hl.not_ge
  refine ⟨u,h1,h2,hq,nu,vu,?_⟩
  intro x hx
  simpa only [max_eq_left le,le,ne,true_and,false_and,or_false] using hm x hx

#print axioms phase_of_reduction
end Cube4Maximum.IntervalA
