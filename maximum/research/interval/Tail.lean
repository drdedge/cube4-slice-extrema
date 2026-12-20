import IntervalA
namespace Cube4Maximum.IntervalA
open Set
noncomputable section
set_option maxHeartbeats 5000000

-- The differential operator (3+u²)∂u + us∂s differentiates along
-- s = p√(3+u²), up to a strictly positive factor.
private def flow (u s : ℝ) :=
  9-36*u+66*u^2+21*u^4+4*u^5 +
    (-27+9*u-99*u^2+9*u^3-36*u^4)*s +
    (27+36*u+27*u^2+12*u^3)*s^2 - (9+9*u+12*u^2)*s^3

private def shifted (x y : ℝ) :=
  20*x^6 + 180*x^5*y + 58.8*x^5 + 60*x^4*y^2 + 463.8*x^4*y + 165.126*x^4 +
  60*x^3*y^3 + 158.4*x^3*y^2 + 1118.844*x^3*y + 281.85096*x^3 +
  149.4*x^2*y^3 + 312.012*x^2*y^2 + 1153.15524*x^2*y + 320.091435*x^2 +
  215.802*x*y^3 + 314.21952*x*y^2 + 915.097797*x*y + 297.059462892*x +
  118.66122*y^3 + 166.916403*y^2 + 220.831107678*y + 45.39914851338

private theorem deriv_s (p u : ℝ) : HasDerivAt (branchS p) (u*branchS p u/(3+u^2)) u := by
  let t := Real.sqrt (3+u^2)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have hi := hasDerivAt_id' u
  have hr : HasDerivAt (fun x : ℝ => Real.sqrt (3+x^2)) (u/t) u := by
    convert ((hi.pow 2).const_add 3).sqrt (by dsimp; positivity) using 1
    simp only [Pi.pow_apply]
    unfold t
    ring
  convert hr.const_mul p using 1
  · rfl
  change u * (p*t) / (3+u^2) = p*(u/t)
  rw [← ht2]
  field_simp

private theorem deriv_q (p u : ℝ) : HasDerivAt (fun x => Q x (branchS p x))
    (flow u (branchS p u)/(3+u^2)) u := by
  let i := hasDerivAt_id' u
  let j := deriv_s p u
  have f := (((((i.const_mul 3).const_add 3).sub ((i.pow 2).const_mul 6)).add
    ((i.pow 3).const_mul 7)).add (i.pow 4))
  have g := ((((i.const_mul 9).const_sub (-9)).add ((i.pow 2).const_mul 3)).sub
    ((i.pow 3).const_mul 9))
  have k := (((i.const_mul 9).const_add 9).add ((i.pow 2).const_mul 3))
  have l := (i.const_add 1).const_mul 3
  convert ((f.add (g.mul j)).add (k.mul (j.pow 2))).sub (l.mul (j.pow 3)) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply,flow]
  field_simp
  ring

private theorem deriv_flow (p u : ℝ) : HasDerivAt (fun x => flow x (branchS p x))
    (shifted (u-0.63) (0.56-branchS p u)/(3+u^2)) u := by
  let i := hasDerivAt_id' u
  let j := deriv_s p u
  have f := (((((i.const_mul 36).const_sub 9).add ((i.pow 2).const_mul 66)).add
    ((i.pow 4).const_mul 21)).add ((i.pow 5).const_mul 4))
  have g := (((((i.const_mul 9).const_add (-27)).sub ((i.pow 2).const_mul 99)).add
    ((i.pow 3).const_mul 9)).sub ((i.pow 4).const_mul 36))
  have k := ((((i.const_mul 36).const_add 27).add ((i.pow 2).const_mul 27)).add
    ((i.pow 3).const_mul 12))
  have l := ((i.const_mul 9).const_add 9).add ((i.pow 2).const_mul 12)
  convert ((f.add (g.mul j)).add (k.mul (j.pow 2))).sub (l.mul (j.pow 3)) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply,shifted]
  field_simp
  ring

private theorem flow_strict (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) :
    StrictMonoOn (fun u => flow u (branchS p u)) (Icc (63/100) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro u _
    exact (deriv_flow p u).continuousAt.continuousWithinAt
  rw [interior_Icc]
  rintro u ⟨hu,hv⟩
  have hp : 0 < p := by linarith
  have hr : Real.sqrt (3+u^2) ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 3+u^2 by positivity)]
  have hx : 0 < u-0.63 := by linarith
  have hy : 0 < 0.56-branchS p u := by
    unfold branchS
    nlinarith [mul_le_mul_of_nonneg_left hr hp.le]
  rw [(deriv_flow p u).deriv]
  unfold shifted
  positivity



private theorem tail_bound (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1)
    (v : ℝ) (hv : 63/100 < v) (hv1 : v < 1)
    (rise : branchVolume p (63/100) < branchVolume p v) :
    branchVolume p v < branchVolume p 1 := by
  obtain ⟨x,⟨hx,hxv⟩,ex⟩ := exists_hasDerivAt_eq_slope (branchVolume p)
    (fun t => (1-t)*Q t (branchS p t)/(16*t^2*Real.sqrt (3+t^2))) hv
    (fun t ht => (branch_deriv p t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => branch_deriv p t (by linarith [ht.1]))
  have pos : 0 < Q x (branchS p x) := by
    have ep := ex.trans_gt (div_pos (sub_pos.mpr rise) (sub_pos.mpr hv))
    by_contra! hn
    exact ep.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hn) (by positivity))
  obtain ⟨a,ha,hb,he⟩ := q_root p hl hh
  have neg : Q (63/100) (branchS p (63/100)) < 0 :=
    (q_anti p hl hh ⟨ha.le,hb.le⟩ ⟨by norm_num,le_rfl⟩ hb).trans_eq he
  obtain ⟨z,⟨hz,hzx⟩,ez⟩ := exists_hasDerivAt_eq_slope
    (fun t => Q t (branchS p t)) (fun t => flow t (branchS p t)/(3+t^2)) hx
    (fun t _ => (deriv_q p t).continuousAt.continuousWithinAt)
    (fun t _ => deriv_q p t)
  have posz : 0 < flow z (branchS p z) := by
    have ep := ez.trans_gt (div_pos (sub_pos.mpr (neg.trans pos)) (sub_pos.mpr hx))
    by_contra! hn
    exact ep.not_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))
  have mi : StrictMonoOn (fun t => Q t (branchS p t)) (Icc x 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t _
      exact (deriv_q p t).continuousAt.continuousWithinAt
    rw [interior_Icc]
    rintro t ⟨ht,ht1⟩
    rw [(deriv_q p t).deriv]
    exact div_pos (posz.trans (flow_strict p hl hh ⟨hz.le,by linarith⟩
      ⟨by linarith,ht1.le⟩ (hzx.trans ht))) (by positivity)
  have mi' : StrictMonoOn (branchVolume p) (Icc v 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · rintro t ⟨ht,_⟩
      exact (branch_deriv p t (by linarith)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    rintro t ⟨ht,ht1⟩
    have pt : 0 < t := by linarith
    rw [(branch_deriv p t pt).deriv]
    exact div_pos (mul_pos (sub_pos.mpr ht1) (pos.trans
      (mi ⟨le_rfl,by linarith⟩ ⟨by linarith,ht1.le⟩ (hxv.trans ht)))) (by positivity)
  exact mi' ⟨le_rfl,hv1.le⟩ ⟨hv1.le,le_rfl⟩ hv1

theorem full_peak (p : ℝ) (hl : 129/500 ≤ p) (hh : 13*p^2 < 1) :
    ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧ 1-u < branchS p u ∧ branchS p u < 1+u ∧
      Q u (branchS p u) = 0 ∧ ∀ v ∈ Icc (1/2) 1, v ≠ u → v ≠ 1 →
      branchVolume p v < max (branchVolume p u) (branchVolume p 1) := by
  obtain ⟨u,h1,h2,h3,h4,h5,hm⟩ := branch_peak p hl hh
  refine ⟨u,h1,h2,h3,h4,h5,?_⟩
  rintro v ⟨hv,hv1⟩ ne ne1
  rcases le_or_gt v (63/100) with le | gt
  · exact (hm v ⟨hv,le⟩ ne).trans_le (le_max_left _ _)
  rcases le_or_gt (branchVolume p v) (branchVolume p (63/100)) with low | high
  · exact (low.trans_lt (hm _ ⟨by norm_num,le_rfl⟩ h2.ne')).trans_le (le_max_left _ _)
  exact (tail_bound p hl hh v gt (hv1.lt_of_ne ne1) high).trans_le (le_max_right _ _)

#print axioms full_peak
end
end Cube4Maximum.IntervalA
