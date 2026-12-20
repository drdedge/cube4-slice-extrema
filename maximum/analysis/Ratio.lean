import Peak

namespace Cube4Maximum

theorem symmetric_ratio (a d : ℝ) (hd : 0 < d) (hle : d ≤ a)
    (hn : a^2+a^2+a^2+d^2 = 1) :
    chamber a a a d (27/100)/(48*a*a*a*d) = branchVolume (d/a) ∧
    a = 1 / Real.sqrt (3+(d/a)^2) := by
  have ha := lt_of_lt_of_le hd hle
  have hs : Real.sqrt (3+(d/a)^2) = 1/a := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    linarith only [hn]
  constructor
  · unfold chamber branchVolume branchS
    rw [hs]
    field_simp
    ring
  · rw [hs]
    field_simp

#print axioms symmetric_ratio
end Cube4Maximum
