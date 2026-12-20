import SlabPartition

namespace Cube4Maximum
open Subdivision

/-- The signed quartic gives a homogeneous inequality before normalisation. -/
theorem small_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (ht : 0 < t) (hu : 7*t < a+b) :
    let s := a+b
    let S := a^2+b^2+c^2+d^2
    0 ≤ t*(192*(20*s^2-17*s*t+28*S)-c^2) -
      34*s*S*(192*(∫ z in (0:ℝ)..t, graphAt a b c d z)) := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  have bound := slabPartition (row a b c d t) hab hbc hcd hd.le ht.le ne hu
  rw [slab_total _ _ _ _ _ ha hb hc hd] at bound
  let s := a+b
  let S := a*a+b*b+c*c+d*d
  let p := a*b*c*d
  let V := ∫ z in (0:ℝ)..t, graphAt a b c d z
  change 0 ≤ p*t*(192*(20*(s*s)-17*(s*t)+28*S)-c*c) -
    34*(s*S)*(192*p-192*a*b*c*d*(1-V)) at bound
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d)
  convert bound using 1
  unfold s S p V
  ring

#print axioms small_positive
end Cube4Maximum
