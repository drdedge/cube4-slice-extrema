import SwitchCheck
import SwitchCross
import FloorBound
import FloorRaw

namespace Cube4Maximum.Switch
open Floor Subdivision
set_option maxHeartbeats 3000000

noncomputable def score (a c d t : ℝ) :=
  let p := pair t+c^2/200000
  if 101/100 ≤ t then min p (min (triple t+((a-c)^2+d^2)/1600000)
    (diag t+(a-d)^2/1200000)) else p

theorem corrected (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1) (tp : 0 < t)
    (w : Bool) (hw : w = true → 101/100 ≤ t)
    (ok : switchGoal w (row a b c d t) (slabNum (allSigns.map liftI) (row a b c d t))) :
    score a c d t ≤ slab a b c d t := by
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have nn : barS (row a b c d t) = 1 := by
    simp only [sq] at n
    exact n
  obtain ⟨i,hi,r,h,l,p⟩ := ok
  let L := diagSlabL (row a b c d t) r
  have hl : 0 < L := ha.trans_le l
  have hq : L*L ≤ 4000000*barS (row a b c d t) := by
    unfold diagSlabNorm at h
    exact floor_linear _ _ _ _ _ _ _ _ (by exact_mod_cast h)
  rw [nn] at hq
  rw [slab_total _ _ _ _ _ ha hb hc hd] at p
  change 0 ≤ switchP i (row a b c d t) (192*a*b*c*d*(1-slab a b c d t)) L at p
  simp only [switchP,nn] at p
  by_cases h2 : i = 2
  · simp only [h2,ite_true] at p
    change 0 ≤ 96*(a*b*c*d)*(100000*(1000*L*(2*1+t*t)-t*(2000000*1+L*L))-1000*L*(c*c))-
      100000000*L*1*(192*a*b*c*d*(1-slab a b c d t)) at p
    have bound : 2*1000*L*Real.sqrt 2 ≤ 2000000+L*L := by
      nlinarith [sq_nonneg (L-1000*Real.sqrt 2),Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have aux : score a c d t ≤ pair t+c^2/200000 := by
      unfold score
      split <;> simp
    apply aux.trans
    unfold pair
    apply le_of_mul_le_mul_left _ (by positivity : 0 < L*(a*b*c*d))
    linarith only [p,mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ a*b*c*d*t)]
  have ht := hw (hi.resolve_left h2)
  simp only [score,ite_eq_left ht]
  apply le_trans (min_le_right _ _)
  by_cases h3 : i = 3
  · simp only [h3,ite_true] at p
    change 0 ≤ 12*(a*b*c*d)*(100000*(18000*L*1*(1+t*t)-t*(9*1+t*t)*(3000000*1+L*L))-
      1000*L*1*((a-c)^2+d^2))-100000000*L*1^2*(192*a*b*c*d*(1-slab a b c d t)) at p
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have bound : 2*1000*L*Real.sqrt 3 ≤ 3000000+L*L := by
      nlinarith [sq_nonneg (L-1000*Real.sqrt 3)]
    have id : triple t = 1-(9*(1+t*t)-Real.sqrt 3*t*(9+t*t))/8 := by
      unfold triple
      linarith only [congrArg (fun z : ℝ => z*z-3*z*Real.sqrt 3*t+3*z*t*t) sq]
    apply le_trans (min_le_left _ _)
    rw [id]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < L*(a*b*c*d))
    linarith only [p,mul_le_mul_of_nonneg_left bound
      (by positivity : 0 ≤ a*b*c*d*t*(9+t*t))]
  · simp only [h2,h3,ite_false,floorP,nn] at p
    change 0 ≤ 16*(a*b*c*d)*(100000*floorB L 1 t-1000*1000^4*L*1*(a-d)^2)-
      100000000*1000^4*L*1^2*(192*a*b*c*d*(1-slab a b c d t)) at p
    have bound := floor_bound_ext L t hl.le (by nlinarith) ht
    apply le_trans (min_le_right _ _)
    unfold diag
    apply le_of_mul_le_mul_left _ (by positivity : 0 < L*(a*b*c*d))
    linarith only [p,mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ a*b*c*d)]

#print axioms corrected
end Cube4Maximum.Switch
