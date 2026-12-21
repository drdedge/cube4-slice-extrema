import FloorBase

namespace Cube4Maximum.Subdivision

theorem floor_linear (a b c d α β γ δ : ℝ) (h : α^2+β^2+γ^2+δ^2 ≤ 4000000) :
    (α*a+β*b+γ*c+δ*d)*(α*a+β*b+γ*c+δ*d) ≤ 4000000*(a*a+b*b+c*c+d*d) := by
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^2+b^2+c^2+d^2 by positivity),
    sq_nonneg (α*b-β*a),sq_nonneg (α*c-γ*a),sq_nonneg (α*d-δ*a),
    sq_nonneg (β*c-γ*b),sq_nonneg (β*d-δ*b),sq_nonneg (γ*d-δ*c)]

theorem floor_bound_ext (l t : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2000) (ht : 101/100 ≤ t) :
    floorB l 1 t ≤ 1000*1000^4*l*(2-t)^4 := by
  let u := l/1000
  have lo : 0 ≤ u := by unfold u; linarith
  have hi : u ≤ 2 := by unfold u; linarith
  have cubic : 16*(1100*t-254*2) ≤ 2000*t*(4+t^2) := by
    linarith only [ht,show 0 ≤ (2*t+506/100)*(t-253/200)^2 from
      mul_nonneg (by linarith) (sq_nonneg _)]
  have bracket : 0 ≤ 1100*t*(6+u)-254*(16+6*u+u^2) := by
    nlinarith [mul_nonneg (show 0 ≤ t-101/100 by linarith) lo, mul_nonneg lo (sub_nonneg.mpr hi)]
  have h : (1100*t-254*u)*(2+u)^2 ≤ 2000*t*(4+t^2) := by
    linarith only [cubic,mul_nonneg (sub_nonneg.mpr hi) bracket]
  have id : l = 1000*u := by unfold u; ring
  rw [id]
  unfold floorB
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (2-u))]

theorem floor_bound (l t : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2000) (ht : 11/10 ≤ t) :
    floorB l 1 t ≤ 1000*1000^4*l*(2-t)^4 :=
  floor_bound_ext l t hl hu (by linarith)

#print axioms floor_bound_ext
#print axioms floor_bound
end Cube4Maximum.Subdivision
