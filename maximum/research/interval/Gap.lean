import IntervalA
namespace Cube4Maximum.IntervalA
open Set
noncomputable section
set_option maxHeartbeats 2500000

private def slope (t u : ℝ) :=
  -(3+u^2)/(16*u) * (4*u*(3-branchS t u)-3*(1+u-branchS t u)^2)

private theorem time_deriv (t u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun p => branchVolume p u) (slope t u) t := by
  let r := Real.sqrt (3+u^2)
  have hr : r^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have s := (hasDerivAt_id' t).mul_const r
  have d := (((s.const_sub (3+u)).pow 3).sub
    ((s.const_sub (3-u)).pow 3)).sub (((s.const_sub (1+u)).pow 3).const_mul 3)
  convert (d.const_mul r).div_const (48*u) using 1
  · rfl
  unfold slope branchS
  change -(3+u^2)/(16*u) * (4*u*(3-t*r)-3*(1+u-t*r)^2) = _

  rw [← hr]
  field_simp
  ring

private theorem diagonal_deriv (t : ℝ) :
    HasDerivAt (fun p => branchVolume p 1) (3*t^2-4*t) t := by
  have h : Real.sqrt (3+(1:ℝ)^2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  convert time_deriv t 1 (by norm_num) using 1
  unfold slope branchS
  rw [h]
  ring

private def bound (t u r : ℝ) :=
  3*(3+u^2)*(1-u)^2 + (64*u-(3+u^2)*r*(6+2*u))*t + 3*((3+u^2)^2-16*u)*t^2

-- Replace the square root by 1.85, then expand in distances from
-- the upper endpoints. Each parenthesis below is positive.
private theorem bound_pos (t u : ℝ) (ht : t ∈ Icc (129/500:ℝ) (139/500))
    (hu : u ∈ Icc (1/2:ℝ) (63/100)) : 0 < bound t u 1.85 := by
  obtain ⟨hl,hr⟩ := ht
  obtain ⟨ha,hb⟩ := hu
  let x := 0.63-u
  let y := 0.278-t
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y; linarith
  have h1 : 0 < 3.231852-1.668*y := by unfold y; linarith
  have h2 : 0 < 25.1442-7.56*x := by unfold x; linarith
  have h3 : 0 < 4.7175903528-1.11566704*x := by unfold x; linarith
  have h4 : 0 < 0.25891621373772-0.844766688176*x := by unfold x; linarith
  have e : bound t u 1.85 =
      3*x^4*y^2+x^4*(3.231852-1.668*y)+x^2*y^2*(25.1442-7.56*x)+0.50336*x^3*y+
      x^2*(4.7175903528-1.11566704*x)+4.1128248*x^2*y+22.319436*x*y^2+
      22.098803584*x*y+4.37678883*y^2+2.87026931052*y+
      (0.25891621373772-0.844766688176*x) := by unfold bound x y; ring
  rw [e]
  positivity

private theorem slope_pos (t u : ℝ) (ht : t ∈ Icc (129/500:ℝ) (139/500))
    (hu : u ∈ Icc (1/2:ℝ) (63/100)) : 0 < slope t u - (3*t^2-4*t) := by
  have hb := bound_pos t u ht hu
  let r := Real.sqrt (3+u^2)
  have hr : r^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have h0 : 0 < u := by linarith [hu.1]
  have h1 : 0 < t := by linarith [ht.1]
  have hr' : 0 < 1.85-r := by nlinarith [hu.2]
  have diff : bound t u r - bound t u 1.85 = (3+u^2)*(1.85-r)*(6+2*u)*t := by
    unfold bound
    ring
  have pos : 0 < bound t u r := hb.trans (sub_pos.mp (diff.symm ▸
    (show 0 < (3+u^2)*(1.85-r)*(6+2*u)*t by positivity)))
  have e : (16*u)*(slope t u - (3*t^2-4*t)) = bound t u r := by
    unfold slope branchS bound
    change (16*u)*(-(3+u^2)/(16*u)*(4*u*(3-t*r)-3*(1+u-t*r)^2)-(3*t^2-4*t)) = _
    field_simp
    rw [← hr]
    ring
  exact pos_of_mul_pos_right (e.trans_gt pos) (by positivity)

theorem gap_mono (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) (63/100)) :
    StrictMonoOn (fun t => branchVolume t u - branchVolume t 1) (Icc (129/500:ℝ) (139/500)) := by
  have d (t : ℝ) := (time_deriv t u (by linarith [hu.1])).sub (diagonal_deriv t)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro t _
    exact (d t).continuousAt.continuousWithinAt
  rw [interior_Icc]
  rintro t ⟨hl,hr⟩
  exact (d t).deriv.trans_gt (slope_pos t u ⟨hl.le,hr.le⟩ hu)

#print axioms gap_mono
end
end Cube4Maximum.IntervalA
