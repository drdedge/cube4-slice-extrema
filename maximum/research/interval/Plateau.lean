import Concentrate

namespace Cube4Maximum

theorem plateau (t : ℝ) (ht : 0 < t) (hu : t < 1 / Real.sqrt 13) :
    ∃ a b : ℝ, (a,b,0,0) ∈ orderedSphere ∧
      ¬(a+b-0-0 < t ∧ t < -a+b+0+0) ∧ graphAt a b 0 0 t = Real.sqrt 13 / 3 := by
  let q := Real.sqrt 13
  have hp : 0 < q := by unfold q; positivity
  have hs : q^2 = 13 := Real.sq_sqrt (by norm_num)
  let a := 3/q
  let b := 2/q
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have gap : t < a-b := by
    change t < 1/q at hu
    simpa only [a,b,← sub_div,show (3:ℝ)-2=1 by norm_num] using hu
  refine ⟨a,b,⟨by change b ≤ a; linarith,hb.le,le_rfl,le_rfl,?_⟩,?_,?_⟩
  · change (3/q)^2+(2/q)^2+(0:ℝ)^2+0^2=1
    field_simp
    linarith
  · intro h
    linarith [h.1]
  have hw : width a b (-t) = 2 := by
    rw [width_eq _ _ _ ha hb,max_eq_left (by linarith : 0 ≤ a + -t + b),
      max_eq_left (by linarith : 0 ≤ a + -t - b),
      max_eq_right (by linarith : -a + -t + b ≤ 0),
      max_eq_right (by linarith : -a + -t - b ≤ 0)]
    field_simp
    ring
  unfold graphAt
  simp only [zero_mul,add_zero,hw,intervalIntegral.integral_const,smul_eq_mul]
  change _ = q/3
  unfold a
  field_simp
  ring

#print axioms plateau
end Cube4Maximum
