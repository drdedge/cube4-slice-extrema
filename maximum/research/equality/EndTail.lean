import IntervalA
namespace Cube4Maximum.IntervalA
set_option maxHeartbeats 2000000

-- Clear the radical and expand in the two nonnegative distances from the endpoints.
private theorem gap (u x : ℝ) (h : 1/2 < u) (hu : u ≤ 1) (hx : 13*x^2 = 3+u^2) :
    x*((3+u-x)^3-(3-u-x)^3-3*(1+u-x)^3) < 16*u := by
  let a := -120*u^4 + 234*u^3 - 486*u^2 + 3406*u - 378
  let b := -208*u^3 - 1638*u^2 + 7488*u - 858
  let y := 2*u-1
  let z := 1-u
  have hy : 0 < y := by unfold y; linarith
  have hz : 0 ≤ z := by unfold z; linarith
  have ha : 0 < a := by
    rw [show a = 2656*y^4 + 18592*y^3*z + 47304*y^2*z^2 + 51350*y*z^3 + 19604*z^4 by
      unfold a y z; ring]
    positivity
  have hs : 0 < 13*a^2 - b^2*(3+u^2) := by
    rw [show 13*a^2 - b^2*(3+u^2) =
      y^2*(159744*y^6 + 2236416*y^5*z + 13850304*y^4*z^2 + 45604832*y^3*z^3 +
        81058432*y^2*z^4 + 72044024*y*z^5 + 24465792*z^6) by
      unfold a b y z; ring]
    positivity
  rw [← hx] at hs
  have hab : b*x < a := by
    by_contra! bad
    linarith only [hs,pow_le_pow_left₀ ha.le bad 2]
  have e : 169*(16*u-x*((3+u-x)^3-(3-u-x)^3-3*(1+u-x)^3)) =
      a-b*x+(-120*u^2+234*u-39*x^2+x*(39*u+117)-126)*(13*x^2-(3+u^2)) := by
    unfold a b; ring
  rw [hx,sub_self,mul_zero,add_zero] at e
  linarith only [hab,e]

theorem end_tail (u : ℝ) (h : 1/2 < u) (hu : u ≤ 1) :
    branchVolume (1/Real.sqrt 13) u < Real.sqrt 13/3 := by
  have pos : 0 < u := by linarith
  let s := branchS (1/Real.sqrt 13) u
  have hs : 13*s^2 = 3+u^2 := by
    unfold s branchS
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    ring
  have he : Real.sqrt (3+u^2) = Real.sqrt 13*s := by
    unfold s branchS
    field_simp
  change Real.sqrt (3+u^2) * ((3+u-s)^3-(3-u-s)^3-3*(1+u-s)^3)/(48*u) < _
  rw [he,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (gap u s h hu hs) (by positivity : 0 < Real.sqrt 13)]

#print axioms end_tail
end Cube4Maximum.IntervalA
