import Peak
import Chamber
import Partition
namespace Cube4Maximum
open Subdivision
noncomputable section

def signedValue (a b c d : ℝ) :=
  total (allSigns.map liftI) (row a b c d (27/100)) / ((27/100)*(48*a*b*c*d))

theorem exclusion (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (hn : a^2+b^2+c^2+d^2 = 1)
    (high : 120778/100000 < signedValue a b c d) :
    a+b-c-d < 27/100 ∧ 27/100 < -a+b+c+d := by
  let x := row a b c d (27/100 : ℝ)
  have ne : x ≠ zero := fun h => hd.ne' (congrFun h 3)
  have he : H x x = 0 := by
    change 10000*(27/100:ℝ)*(27/100)-729*(a*a+b*b+c*c+d*d) = 0
    linarith
  rcases sorted_partition x hab hbc hcd hd.le (show (0:ℝ) ≤ 27/100 by norm_num) ne he with h | h
  · exact h
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  unfold signedValue at high
  rw [lt_div_iff₀ (by positivity)] at high
  unfold compactBound at h
  change 10000000*total (allSigns.map liftI) (row a b c d (27/100:ℝ)) ≤
    48*27*120778*a*b*c*d at h
  linarith

theorem signed_closed (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hl : a+b-c-d ≤ 27/100)
    (hu : 27/100 ≤ -a+b+c+d) :
    signedValue a b c d = chamber a b c d (27/100)/(48*a*b*c*d) := by
  unfold signedValue
  rw [closed_formula a b c d _ hab hbc hcd hd hl hu, mul_div_mul_left _ _ (by norm_num)]

#print axioms exclusion
end
end Cube4Maximum
