import EarlyPartition
import Formula

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 1500000

/-- Each leaf certifies one of two bounds. Cancel the positive common
factor before passing to a limit with vanishing coordinates. -/
theorem early_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (ht : 0 < t) (hu : 575*t < 100*a+42*b+32*c+27*d) :
    let u := 5*(a+b)+2*(c+d)
    let B := (u+5*t)^2+50*(a^2+b^2+c^2+d^2)-2*(5*t)^2
    let l := a+b+c+d
    let S := a^2+b^2+c^2+d^2
    0 ≤ (960*u - B*48*graphAt a b c d t)*u - 10*c^2 ∨
    0 ≤ 100*(384*l^2*S-32*l^4-192*t^2*(l^2+4*S)+384*l*t^3)-S*(a-d)^2 -
      800*l*S^2*48*graphAt a b c d t := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  have bound := earlyPartition (row a b c d t) hab hbc hcd hd.le ht.le ne hu
  rw [graph_total _ _ _ _ _ ha hb hc hd] at bound
  let u := 5*(a+b)+2*(c+d)
  let l := a+b+c+d
  let S := a*a+b*b+c*c+d*d
  let N := t*(48*a*b*c*d*graphAt a b c d t)
  change 0 ≤ (960*u*(a*b*c*d)*t - ((u+5*t)^2+50*S-2*(5*t)^2)*N)*u - 10*(c*c)*(a*b*c*d)*t ∨
    0 ≤ (a*b*c*d)*t*(100*(384*l^2*S-32*l^4-192*t^2*(l^2+4*S)+384*l*t^3)-S*(a-d)^2)
      - 800*l*S^2*N at bound
  rcases bound with h | h
  · left
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d*t)
    convert h using 1
    unfold N S u
    ring
  · right
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d*t)
    convert h using 1
    unfold N S l
    ring

#print axioms early_positive
end Cube4Maximum
