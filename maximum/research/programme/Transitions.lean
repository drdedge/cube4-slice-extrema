import FiveFormula
import Section5

namespace Cube4Maximum.Transitions
open MeasureTheory
noncomputable section

/-- Conditioning on a single coordinate b of a unit normal leaves a
rescaled profile f in the remaining coordinates. -/
def tilted (f : ℝ → ℝ) (t b : ℝ) :=
  (∫ s in (t-b)/Real.sqrt (1-b^2)..(t+b)/Real.sqrt (1-b^2), f s) / (2*b)

/-- A necessary endpoint balance for any interior extremum of a tilted profile. -/
theorem balance (f : ℝ → ℝ) (hf : Continuous f) (t b : ℝ) (hb : 0 < b) (hu : b < 1)
    (he : IsLocalExtr (tilted f t) b) :
    let r := Real.sqrt (1-b^2)
    (1+b*t)*f ((t+b)/r) + (1-b*t)*f ((t-b)/r) = 2*r^3*tilted f t b := by
  let R (x : ℝ) := Real.sqrt (1-x^2)
  let F (x : ℝ) := ∫ u in (0:ℝ)..x, f u
  have dF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have eq : tilted f t = fun x => (F ((t+x)/R x) - F ((t-x)/R x))/(2*x) := by
    funext x
    unfold F tilted R
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  have pos : 0 < 1-b^2 := by nlinarith
  have hr : 0 < R b := Real.sqrt_pos.mpr pos
  have sq : R b ^ 2 = 1-b^2 := Real.sq_sqrt pos.le
  have dr : HasDerivAt R (-b/R b) b := by
    convert (((hasDerivAt_id' b).pow 2).const_sub 1).sqrt pos.ne' using 1
    simp only [Pi.pow_apply, R]
    ring
  have dp : HasDerivAt (fun x => (t+x)/R x) ((1+b*t)/R b^3) b := by
    convert ((hasDerivAt_id' b).const_add t).div dr hr.ne' using 1
    field_simp
    linarith
  have dm : HasDerivAt (fun x => (t-x)/R x) ((b*t-1)/R b^3) b := by
    convert ((hasDerivAt_id' b).const_sub t).div dr hr.ne' using 1
    field_simp
    linarith
  rw [eq] at he ⊢
  have h := he.hasDerivAt_eq_zero (((dF _ |>.comp b dp).sub (dF _ |>.comp b dm)).div
    ((hasDerivAt_id' b).const_mul 2) (by positivity))
  change (1+b*t)*f ((t+b)/R b) + (1-b*t)*f ((t-b)/R b) =
    2*R b^3*((F ((t+b)/R b)-F ((t-b)/R b))/(2*b))
  simp only [Pi.sub_apply, Function.comp_apply] at h
  field_simp at h ⊢
  linarith only [h]

#print axioms balance

def witness (t : ℝ) := section5 (6/13) (6/13) (6/13) (6/13) (5/13) t
def diagonal (x t : ℝ) := section5 x x x x x t

private theorem diag_formula (x t : ℝ) (hx : 0 < x) (ht : 0 ≤ t) :
    diagonal x t = (ramp 4 (5*x-t) - 5*ramp 4 (3*x-t) + 10*ramp 4 (x-t)) /
      (384*x^5) := by
  unfold diagonal
  rw [section5_formula _ _ _ _ _ _ hx hx hx hx hx]
  simp only [signed5,diffRamp]
  have zero (u : ℝ) (h : u ≤ 0) : ramp 4 u = 0 := by
    simp [ramp, max_eq_right h]
  ring_nf
  rw [zero (-t-x) (by linarith), zero (-t-x*3) (by linarith), zero (-t-x*5) (by linarith)]
  ring

set_option maxHeartbeats 2500000 in
private theorem values :
    witness 0 = 12337/9216 ∧ witness 1 = 5707/17280 ∧ witness 2 = 13/30720 := by
  have eval (t : ℝ) := section5_formula (6/13) (6/13) (6/13) (6/13) (5/13) t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [witness, eval, signed5, diffRamp, ramp, max_def]

private theorem signs (x : ℝ) (hx : 0 < x) (hs : x^2 = 1/5) :
    witness 0 < diagonal x 0 ∧ diagonal x 1 < witness 1 ∧ witness 2 < diagonal x 2 := by
  have lo : 44721359/100000000 < x := by nlinarith
  have hi : x < 44721360/100000000 := by nlinarith
  obtain ⟨v₀,v₁,v₂⟩ := values
  rw [v₀,v₁,v₂,diag_formula _ _ hx (by norm_num),diag_formula _ 1 hx (by norm_num),
    diag_formula _ 2 hx (by norm_num)]
  have den : 0 < 384*x^5 := by positivity
  simp only [ramp, lt_div_iff₀ den, div_lt_iff₀ den]
  refine ⟨?_,?_,?_⟩
  · repeat' rw [max_eq_left (by linarith)]
    linarith only [hi,congrArg (fun z => (-12337*x^3/24+230*x^2-12337*x/120+46)*z) hs]
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_right (by linarith)]
    linarith only [hi,congrArg (fun z => (-5707*x^3/45+220*x^2+3293*x/225-76)*z) hs]
  · rw [max_eq_left (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
    linarith only [hi,congrArg (fun z => (-13*x^3/80+625*x^2-400013*x/400+725)*z) hs]

private theorem cont (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Continuous (section5 a a a a b) := by
  simp_rw [show section5 a a a a b = fun t => signed5 a a a a b 4 (-t) /
    (384*a*a*a*a*b) from funext fun t => section5_formula _ _ _ _ _ t ha ha ha ha hb]
  unfold signed5 diffRamp ramp
  fun_prop

/-- Two distinct crossings of fixed directions. No assertion of global optimality. -/
theorem crossings :
    let x := 1 / Real.sqrt 5
    witness 0 < diagonal x 0 ∧ diagonal x 1 < witness 1 ∧ witness 2 < diagonal x 2 ∧
    (∃ t ∈ Set.Ioo (0:ℝ) 1, witness t = diagonal x t) ∧
    (∃ t ∈ Set.Ioo (1:ℝ) 2, witness t = diagonal x t) := by
  let x := 1 / Real.sqrt 5
  have hx : 0 < x := by unfold x; positivity
  have hs : x^2 = 1/5 := by unfold x; rw [div_pow,Real.sq_sqrt (by norm_num),one_pow]
  obtain ⟨a,b,c⟩ := signs x hx hs
  have h : Continuous (witness - diagonal x) :=
    (cont _ _ (by norm_num) (by norm_num)).sub (cont x x hx hx)
  refine ⟨a,b,c,?_,?_⟩
  · obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo zero_le_one h.continuousOn
      (show (0:ℝ) ∈ Set.Ioo ((witness - diagonal x) 0) ((witness - diagonal x) 1)
        from ⟨sub_neg.mpr a, sub_pos.mpr b⟩)
    exact ⟨t,ht,sub_eq_zero.mp eq⟩
  · obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo' (show (1:ℝ) ≤ 2 by norm_num) h.continuousOn
      (show (0:ℝ) ∈ Set.Ioo ((witness - diagonal x) 2) ((witness - diagonal x) 1)
        from ⟨sub_neg.mpr c, sub_pos.mpr b⟩)
    exact ⟨t,ht,sub_eq_zero.mp eq⟩

#print axioms crossings
end
end Cube4Maximum.Transitions
