import LowPartition
import Formula

namespace Cube4Maximum
open Subdivision

/-- Cancel the positive offset and coordinates before passing to the boundary. -/
theorem low_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (ht : 0 < t) (hu : 9*t < a+b) :
    let u := 5*(a+b)+2*(c+d)
    let B := (u+5*t)^2+50*(a^2+b^2+c^2+d^2)-2*(5*t)^2
    0 ≤ (960*u - B*48*graphAt a b c d t)*u - 10*c^2 := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  have bound := lowPartition (row a b c d t) hab hbc hcd hd.le ht.le ne hu
  rw [graph_total _ _ _ _ _ ha hb hc hd] at bound
  let u := 5*(a+b)+2*(c+d)
  change 0 ≤ (960*u*(a*b*c*d)*t - ((u+5*t)^2+50*(a*a+b*b+c*c+d*d)-2*(5*t)^2)*
    (t*(48*a*b*c*d*graphAt a b c d t)))*u - 10*(c*c)*(a*b*c*d)*t at bound
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d*t)
  convert bound using 1
  unfold u
  ring

#print axioms low_positive
end Cube4Maximum
