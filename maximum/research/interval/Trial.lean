import IntervalA
namespace Cube4Maximum.IntervalA
open Set
set_option maxHeartbeats 2000000
noncomputable section

def barrier (p : ℝ) :=
  let D := 1/13-p^2
  1/3-169*D/96-9*D^2/(1-6*D)

private theorem trial_param (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1/10 ∧ branchS p (1/2+v) = 1/2-v/3 := by
  let f := fun v : ℝ => p^2*(3+(1/2+v)^2)-(1/2-v/3)^2
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < 0 := by unfold f; linarith
  have h1 : 0 < f (1/10) := by unfold f; nlinarith
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/10 by norm_num)
    hc.continuousOn (show 0 ∈ Icc _ _ from ⟨h0.le,h1.le⟩)
  refine ⟨v,hv.1.lt_of_ne (by intro e; subst v; exact h0.ne he),hv.2,?_⟩
  have hp : 0 < p := by linarith
  have hs : 0 < branchS p (1/2+v) := by unfold branchS; positivity
  have h2 : (branchS p (1/2+v))^2 = (1/2-v/3)^2 := by
    unfold branchS
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact sub_eq_zero.mp he
  nlinarith [hv.2]

private theorem gap_poly (v : ℝ) (h : 0 < v) (k : v ≤ 1/10) :
    0 < 97760*v^6-108784*v^5-310336*v^4-884640*v^3-933726*v^2+168903*v+13356 := by
  linarith [pow_le_pow_left₀ h.le k 2,pow_le_pow_left₀ h.le k 3,
    pow_le_pow_left₀ h.le k 4,pow_le_pow_left₀ h.le k 5,pow_nonneg h.le 6]

theorem trial_bound (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) :
    ∃ u ∈ U, 1-u < branchS p u ∧ branchS p u < 1+u ∧
      barrier p < p * branchVolume p u := by
  obtain ⟨v,h,k,eq⟩ := trial_param p hl hh
  refine ⟨1/2+v,⟨by linarith,by linarith⟩,by linarith,by linarith,?_⟩
  have hsq : p^2 = (1/2-v/3)^2/(3+(1/2+v)^2) := by
    rw [eq_div_iff (by positivity),← eq]
    unfold branchS
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hp : 0 < 188*v^2-228*v+507 := by nlinarith
  have hden : 1-6*(1/13-p^2) =
      (188*v^2-228*v+507)/(39*(4*v^2+4*v+13)) := by
    rw [hsq]
    field_simp
    ring
  apply sub_pos.mp
  have eg : p * branchVolume p (1/2+v) - barrier p =
      v^2*(97760*v^6-108784*v^5-310336*v^4-884640*v^3-933726*v^2+168903*v+13356) /
      (2106*(2*v+1)*(4*v^2+4*v+13)*(188*v^2-228*v+507)) := by
    unfold branchVolume barrier
    dsimp only
    rw [← mul_div_assoc,← mul_assoc,← branchS,eq,hden,hsq]
    generalize ht : 188*v^2-228*v+507 = q
    have hq : 0 < q := ht ▸ hp
    field_simp
    rw [←ht]
    ring
  rw [eg]
  have := gap_poly v h k
  positivity

theorem peak_bound (p u : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1)
    (hm : ∀ v ∈ Icc (1/2) (63/100), v ≠ u → branchVolume p v < branchVolume p u) :
    barrier p < p * branchVolume p u := by
  obtain ⟨v,hv,_,_,he⟩ := trial_bound p hl hh
  by_cases h : v = u
  · rwa [←h]
  exact he.trans (mul_lt_mul_of_pos_left (hm v hv h) (by linarith))

#print axioms trial_bound
#print axioms peak_bound
end
end Cube4Maximum.IntervalA
