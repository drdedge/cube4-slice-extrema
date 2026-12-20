import WiderPartition

namespace Cube4Maximum
open Subdivision

/-- The signed quartic gives a homogeneous inequality before normalisation. -/
theorem wider_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (ht : 0 < t) (hu : a+b < 7*t) :
    let S := a^2+b^2+c^2+d^2
    10000*S*(∫ z in (0:ℝ)..t, graphAt a b c d z) ≤ 1104*S+39840*t^2 := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  have bound := widerPartition (row a b c d t) hab hbc hcd hd.le ht.le ne hu
  rw [slab_total _ _ _ _ _ ha hb hc hd] at bound
  let S := a*a+b*b+c*c+d*d
  let p := a*b*c*d
  let V := ∫ z in (0:ℝ)..t, graphAt a b c d z
  change 0 ≤ 192*(p*(1104*S+39840*(t*t))) -
    10000*(S*(192*p-192*a*b*c*d*(1-V))) at bound
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 192*(a*b*c*d))
  unfold S p V at bound
  linarith only [bound]

#print axioms wider_positive
end Cube4Maximum
