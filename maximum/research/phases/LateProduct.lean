import Offset

namespace Cube4Maximum

theorem late_product (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b)
    (_hd : 0 ≤ d) (hs : d ≤ 67/1000) (n : a^2+b^2+c^2+d^2=1)
    (ht : 17/10 ≤ t) (h : t < a+b+c+d) : 26/100 ≤ c ∧ 6/100 ≤ a*b*c := by
  have cc : 26/100 ≤ c := by
    by_contra! hc
    have h1 : (1633/1000-c)^2 ≤ (a+b)^2 := by
      apply pow_le_pow_left₀ <;> linarith
    nlinarith [sq_nonneg (a-b),sq_nonneg d,
      mul_nonneg (show 0 ≤ 26/100-c by linarith) (show 0 ≤ 2-3*c by linarith)]
  refine ⟨cc, ?_⟩
  have lower : 1/4 ≤ a*b := by
    rcases le_total (1/2) c with hc|hc
    · nlinarith [mul_nonneg (show 0 ≤ a-1/2 by linarith) (show 0 ≤ b-1/2 by linarith)]
    have h1 : (1633/1000-c)^2 ≤ (a+b)^2 := by
      apply pow_le_pow_left₀ <;> linarith
    nlinarith [sq_nonneg (1/2-c),sq_nonneg d]
  nlinarith [mul_le_mul_of_nonneg_right lower (show 0 ≤ c by linarith)]

end Cube4Maximum
