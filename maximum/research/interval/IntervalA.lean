import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Monotone

namespace Cube4Maximum.IntervalA
open Set
set_option maxHeartbeats 2000000
noncomputable section

def branchS (p u : ℝ) := p * Real.sqrt (3+u^2)
def branchVolume (p u : ℝ) := Real.sqrt (3+u^2) *
  ((3+u-branchS p u)^3-(3-u-branchS p u)^3-3*(1+u-branchS p u)^3)/(48*u)

theorem branch_deriv (p u : ℝ) (hu : 0 < u) :
    HasDerivAt (branchVolume p) ((1-u)*Q u (branchS p u)/(16*u^2*Real.sqrt (3+u^2))) u := by
  let t := Real.sqrt (3+u^2)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have hi := hasDerivAt_id' u
  have hr : HasDerivAt (fun x : ℝ => Real.sqrt (3+x^2)) (u/t) u := by
    convert ((hi.pow 2).const_add 3).sqrt (by dsimp; positivity) using 1
    simp only [Pi.pow_apply]
    unfold t
    ring
  have hs : HasDerivAt (branchS p) (u*branchS p u/(3+u^2)) u := by
    convert hr.const_mul (p) using 1
    · rfl
    change u * (p*t) / (3+u^2) = p*(u/t)
    rw [← ht2]
    field_simp
  have hN := ((((hi.const_add 3).sub hs).pow 3).sub
    (((hi.const_sub 3).sub hs).pow 3)).sub ((((hi.const_add 1).sub hs).pow 3).const_mul 3)
  convert (hr.mul hN).div (hi.const_mul 48) (by dsimp; positivity) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  have h := derivative_numerator u (branchS p u)
  dsimp only at h
  change _ = _
  generalize htdef : Real.sqrt (3+u^2) = v
  have htv : v = t := htdef.symm
  rw [htv]
  field_simp
  rw [ht2]
  norm_num
  linarith only [congrArg (fun z : ℝ => (3+u^2)*z) h]


def U : Set ℝ := Icc (1/2) (63/100)
def S : Set ℝ := Icc (45/100) (52/100)

private theorem qu_neg (u s : ℝ) (hu : u ∈ U) (hs : s ∈ S) :
    3-12*u+21*u^2+4*u^3+(-9+6*u-27*u^2)*s+(9+6*u)*s^2-3*s^3 < 0 := by
  obtain ⟨hl,hr⟩ := hu
  obtain ⟨ht,hb⟩ := hs
  let x := 63/100-u
  let y := s-45/100
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y; linarith
  have h : 0 < 4*x^3+27*x^2*y+x*(7.8288-16.41*x-22.62*y)+6*x*y^2+
      3*y^3+y*(6.2568-8.73*y)+0.081672 := by
    have : 0 ≤ 7.8288-16.41*x-22.62*y := by unfold x y; linarith
    have : 0 ≤ 6.2568-8.73*y := by unfold y; linarith
    positivity
  unfold x y at h
  linarith only [h]

private theorem qs_neg (u s : ℝ) (hu : u ∈ U) (hs : s ∈ S) :
    (-9-9*u+3*u^2-9*u^3)+2*(9+9*u+3*u^2)*s-9*(1+u)*s^2 < 0 := by
  obtain ⟨hl,hr⟩ := hu
  obtain ⟨ht,hb⟩ := hs
  let x := 63/100-u
  let y := s-45/100
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y; linarith
  have h : 0 < x^2*(11.31-9*x-6*y)+x*y*(17.46-9*y)+14.67*y^2+
      (4.425768-6.2568*x-18.5184*y) := by
    have : 0 ≤ 11.31-9*x-6*y := by unfold x y; linarith
    have : 0 ≤ 17.46-9*y := by unfold y; linarith
    have : 0 < 4.425768-6.2568*x-18.5184*y := by unfold x y; linarith
    positivity
  unfold x y at h
  linarith only [h]

theorem anti_u (s : ℝ) (hs : s ∈ S) : StrictAntiOn (fun u => Q u s) U := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold Q; fun_prop
  rw [interior_Icc]
  intro u hu
  let i := hasDerivAt_id' u
  have d := (((((((i.const_mul 3).const_add 3).sub ((i.pow 2).const_mul 6)).add
    ((i.pow 3).const_mul 7)).add (i.pow 4)).add
    (((((i.const_mul 9).const_sub (-9)).add ((i.pow 2).const_mul 3)).sub
      ((i.pow 3).const_mul 9)).mul_const s)).add
    ((((i.const_mul 9).const_add 9).add ((i.pow 2).const_mul 3)).mul_const (s^2))).sub
    (((i.const_add 1).const_mul 3).mul_const (s^3))
  apply lt_of_eq_of_lt d.deriv
  norm_num
  linarith only [qu_neg u s ⟨hu.1.le,hu.2.le⟩ hs]

theorem anti_s (u : ℝ) (hu : u ∈ U) : StrictAntiOn (Q u) S := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold Q; fun_prop
  rw [interior_Icc]
  intro s hs
  let i := hasDerivAt_id' s
  have d := (((i.const_mul (-9-9*u+3*u^2-9*u^3)).const_add
    (3+3*u-6*u^2+7*u^3+u^4)).add ((i.pow 2).const_mul (9+9*u+3*u^2))).sub
    ((i.pow 3).const_mul (3*(1+u)))
  apply lt_of_eq_of_lt d.deriv
  norm_num
  linarith only [qs_neg u s hu ⟨hs.1.le,hs.2.le⟩]



theorem s_bounds (p u : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) (hu : u ∈ U) :
    branchS p u ∈ S := by
  have hr : (branchS p u)^2 = p^2*(3+u^2) := by
    unfold branchS
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hp : 0 < p := by linarith
  have h : 0 < branchS p u := by unfold branchS; positivity
  obtain ⟨ha,hb⟩ := hu
  constructor
  · have he := mul_le_mul (show (129/500:ℝ)^2 ≤ p^2 by nlinarith)
      (show (13/4:ℝ) ≤ 3+u^2 by nlinarith) (by norm_num) (sq_nonneg p)
    nlinarith
  · have he := mul_le_mul (show p^2 ≤ (1/13:ℝ) by linarith)
      (show 3+u^2 ≤ 34/10 by nlinarith) (by positivity) (by norm_num)
    nlinarith

theorem q_anti (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) :
    StrictAntiOn (fun u => Q u (branchS p u)) U := by
  intro u hu v hv h
  have hsu := s_bounds p u hl hh hu
  have hsv := s_bounds p v hl hh hv
  have hs : branchS p u < branchS p v := by
    have hu0 : 1/2 ≤ u := hu.1
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)) (by linarith)
  exact (anti_s v hv hsu hsv hs).trans (anti_u _ hsu hu hv h)

theorem q_root (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) :
    ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧ Q u (branchS p u) = 0 := by
  have h (u : ℝ) : (branchS p u)^2 = p^2*(3+u^2) := by
    unfold branchS
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have low : 0 < Q (1/2) (branchS p (1/2)) := by
    have hs : branchS p (1/2) < 1/2 := by nlinarith [h (1/2)]
    have hu : (1/2:ℝ) ∈ U := by norm_num [U]
    have e : Q (1/2:ℝ) (1/2) = 0 := by norm_num [Q]
    exact e.symm.trans_lt (anti_s _ hu (s_bounds _ _ hl hh hu) (by norm_num [S]) hs)
  have high : Q (63/100) (branchS p (63/100)) < 0 := by
    have hu : (63/100:ℝ) ∈ U := by norm_num [U]
    have hm := s_bounds _ _ hl hh hu
    have hp : 45/100 ≤ branchS p (63/100) := hm.1
    have hs : 4753/10000 < branchS p (63/100) := by nlinarith [h (63/100)]
    have e : Q (63/100:ℝ) (4753/10000) < 0 := by norm_num [Q]
    exact (anti_s _ hu (by norm_num [S]) hm hs).trans e
  have hc : Continuous (fun u => Q u (branchS p u)) := by unfold Q branchS; fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (show (1/2:ℝ) ≤ 63/100 by norm_num)
    hc.continuousOn (show 0 ∈ Icc _ _ from ⟨high.le,low.le⟩)
  refine ⟨u,hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_,he⟩
  · intro h; subst u; exact low.ne he.symm
  · intro h; subst u; exact high.ne he


theorem branch_peak (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) :
    ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧ 1-u < branchS p u ∧ branchS p u < 1+u ∧
      Q u (branchS p u) = 0 ∧ ∀ v ∈ Icc (1/2) (63/100), v ≠ u →
      branchVolume p v < branchVolume p u := by
  obtain ⟨u,h1,h2,h⟩ := q_root p hl hh
  have hu : u ∈ U := ⟨h1.le,h2.le⟩
  have hs := s_bounds p u hl hh hu
  refine ⟨u,h1,h2,?_,?_,h,?_⟩
  · by_contra! bad
    have hmem : 1-u ∈ S := ⟨hs.1.trans bad,by linarith⟩
    have hi := (anti_s u hu).antitoneOn hs hmem bad
    have e : Q u (1-u) = 8*u^3*(2*u-1) := by unfold Q; ring
    have up : 0 < u := by linarith
    have vp : 0 < 2*u-1 := by linarith
    have : 0 < 8*u^3*(2*u-1) := by positivity
    linarith
  · have : branchS p u ≤ 52/100 := hs.2
    linarith
  have mono : StrictMonoOn (branchVolume p) (Icc (1/2) u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · rintro v ⟨hv,_⟩
      exact (branch_deriv p v (by linarith)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    rintro v ⟨hv,hvu⟩
    have hv0 : 0 < v := by linarith
    have hp := h.symm.trans_lt (q_anti p hl hh ⟨hv.le,(hvu.trans h2).le⟩ hu hvu)
    rw [(branch_deriv p v hv0).deriv]
    exact div_pos (mul_pos (by linarith) hp) (by positivity)
  have anti : StrictAntiOn (branchVolume p) (Icc u (63/100)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · rintro v ⟨hv,_⟩
      exact (branch_deriv p v (by linarith)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    rintro v ⟨huv,hv⟩
    have hv0 : 0 < v := by linarith
    have hn := (q_anti p hl hh hu ⟨(h1.trans huv).le,hv.le⟩ huv).trans_eq h
    rw [(branch_deriv p v hv0).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hn) (by positivity)
  intro v hv ne
  rcases lt_or_gt_of_ne ne with hvu | huv
  · exact mono ⟨hv.1,hvu.le⟩ ⟨h1.le,le_rfl⟩ hvu
  · exact anti ⟨le_rfl,h2.le⟩ ⟨huv.le,hv.2⟩ huv

theorem root_decreases (p q u v : ℝ) (hl : 129/500 ≤ p) (hpq : p < q)
    (hh : 13*q^2 < 1) (hu : u ∈ U) (hv : v ∈ U)
    (hp : Q u (branchS p u) = 0) (hq : Q v (branchS q v) = 0) : v < u := by
  have hm : 13*p^2 < 1 := by nlinarith
  have hs : branchS p u < branchS q u := mul_lt_mul_of_pos_right hpq (by positivity)
  have h := anti_s u hu (s_bounds _ _ hl hm hu)
    (s_bounds _ _ (hl.trans hpq.le) hh hu) hs
  by_contra! bad
  have := (q_anti q (hl.trans hpq.le) hh).antitoneOn hu hv bad
  linarith

#print axioms branch_peak
#print axioms root_decreases
end
end Cube4Maximum.IntervalA
