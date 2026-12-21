import EnvelopeCheck
import DiagChord
import SlabCross
import SlabNear

namespace Cube4Maximum.SlabPeak
open Subdivision
set_option maxHeartbeats 2200000

/-- Only the middle band needs a supporting line in squared offset. -/
def band (w : Nat) (t : ℝ) : Prop :=
  (w = 0 ∧ 17/100 ≤ t ∧ t ≤ 23/100) ∨
  (w = 1 ∧ 82/100 ≤ t ∧ t ≤ 829/1000) ∨
  (w = 2 ∧ 82/100 ≤ t ∧ t ≤ 95/100)

noncomputable def cap (t a c d : ℝ) :=
  max (Pair.tail t (Pair.peak t)) (diag t) - min (c^2) ((a-d)^2)/1000000

private theorem support_line (t : ℝ) (ht : 82/100 ≤ t) (hu : t ≤ 829/1000) :
    620927/1000000+324/1000*t^2 ≤ diag t := by
  have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu))
    (show 0 ≤ -t^2/4+3053/12000*t+10961737/12000000 by nlinarith)
  unfold diag
  linarith only [p,hu]

theorem late_pair (t : ℝ) (ht : 82/100 ≤ t) (hu : t ≤ 95/100) :
    Pair.tail t (Pair.peak t) = (1+t^2)/2 := by
  have r : 14/10 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [Pair.peak_value (by linarith) (by linarith),ite_eq_right (by nlinarith)]

private theorem from_pair (t a c d V : ℝ)
    (h : V+c^2/1000000 ≤ Pair.tail t (Pair.peak t)) : V ≤ cap t a c d := by
  unfold cap
  linarith only [h,le_max_left (Pair.tail t (Pair.peak t)) (diag t),min_le_left (c^2) ((a-d)^2)]

private theorem from_diag (t a c d V : ℝ)
    (h : (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-V)) : V ≤ cap t a c d := by
  have m := le_max_right (Pair.tail t (Pair.peak t)) (diag t)
  unfold cap diag
  unfold diag at m
  linarith only [h,m,min_le_right (c^2) ((a-d)^2),sq_nonneg (a-d)]

private theorem early (a b c d t V : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1) (ht : 17/100 ≤ t) (hu : t ≤ 23/100)
    (p : 0 ≤ envPair 0 (row a b c d t) (192*a*b*c*d*(1-V))) : V ≤ cap t a c d := by
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  let s := a+b
  have hs : 1 ≤ s := by
    unfold s
    nlinarith [mul_le_mul bc (bc.trans ab) hc.le hb.le,
      mul_le_mul (cd.trans bc) (cd.trans (bc.trans ab)) hd.le hb.le]
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have upper : s ≤ Real.sqrt 2 := by
    unfold s
    nlinarith [sq_nonneg (a-b),sq_nonneg c,sq_nonneg d,Real.sqrt_nonneg 2]
  have gap : 20*s^2+28 ≤ 34*s*Real.sqrt 2 := by
    have pos : 0 ≤ 20*s-14*Real.sqrt 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) pos]
  have nn : barS (row a b c d t) = 1 := by simp only [sq] at n; exact n
  change 0 ≤ slabP (row a b c d t) (192*a*b*c*d*(1-V)) * s at p
  rw [slabP,nn] at p
  change 0 ≤ (a*b*c*d*t*(192*(20*(s*s)-17*(s*t)+28*1)-c*c) -
      34*(s*1)*(192*(a*b*c*d)-192*a*b*c*d*(1-V)))*s at p
  have h : 0 ≤ t*(192*(20*s^2-17*s*t+28)-c^2)-34*s*192*V := by
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d*s)
    linarith only [p]
  apply from_pair
  rw [Pair.peak_value (by linarith) (by linarith),ite_eq_left
    (show Real.sqrt 2*t ≤ 1 by nlinarith [show Real.sqrt 2 ≤ 2 by nlinarith])]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
  linarith only [h,mul_le_mul_of_nonneg_left gap (show 0 ≤ t by linarith),
    mul_nonneg (show 0 ≤ t-34*s*192/1000000 by nlinarith) (sq_nonneg c)]

private theorem moving_or_line (a b c d t V : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1)
    (ht : 82/100 ≤ t) (hu : t ≤ 95/100)
    (p : 0 ≤ envPair 1 (row a b c d t) (192*a*b*c*d*(1-V)) ∨
      (t ≤ 829/1000 ∧ 0 ≤ envLine (row a b c d t) (192*a*b*c*d*(1-V)))) :
    V ≤ cap t a c d := by
  have nn : barS (row a b c d t) = 1 := by simp only [sq] at n; exact n
  let P := 100*(1*(192*a*b*c*d*(1-V))-(a*b*c*d)*(96*(1-t*t)+c*c))+
    99*(a*b*c*d)*(c*c)
  have eq : envPair 1 (row a b c d t) (192*a*b*c*d*(1-V)) = P := by
    simp only [envPair,ne_eq,one_ne_zero,not_false_eq_true,ite_true,highP,highG,nn]
    rfl
  rcases p with p|⟨up,p⟩
  · rw [eq] at p
    apply from_pair
    rw [late_pair _ ht hu]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d)
    unfold P at p
    linarith only [p,show 0 ≤ a*b*c*d*c^2 by positivity]
  · rw [envLine,eq,nn] at p
    change 0 ≤ 10000*P+(a*b*c*d)*(192*120927*1-192*176000*(t*t)) at p
    have g : V+c^2/1000000 ≤ 620927/1000000+324/1000*t^2 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d)
      unfold P at p
      linarith only [p,show 0 ≤ a*b*c*d*c^2 by positivity]
    unfold cap
    linarith only [g,support_line _ ht up,min_le_left (c^2) ((a-d)^2),
      le_max_right (Pair.tail t (Pair.peak t)) (diag t)]

theorem pair_chamber (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1) (ht : 82/100 ≤ t) (hu : t ≤ 95/100)
    (lo : a-b+c+d ≤ t) (hi : t ≤ a+b-c-d) :
    slabAt ![a,b,c,d] t ≤ cap t a c d := by
  have hb := (hd.trans_le cd).trans_le bc
  have ha := hb.trans_le ab
  have g := slab_pair_gap a b c d t ab bc cd hd.le n hb lo hi
  apply from_pair
  rw [late_pair _ ht hu]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*a*b)
  have p : 4*a*b/1000000 ≤ t^2-2/3 := by
    nlinarith [sq_nonneg c,sq_nonneg d,sq_nonneg (a-b)]
  linarith only [g,sq_nonneg ((a+b)*t-1),mul_le_mul_of_nonneg_right p (sq_nonneg c),
    mul_nonneg (sq_nonneg d) (show 0 ≤ t^2-2/3 by nlinarith)]

theorem estimate (a b c d t V : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1) (w : Nat) (hw : band w t)
    (p : envGoal w (row a b c d t) (192*a*b*c*d*(1-V))) : V ≤ cap t a c d := by
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  rcases p with p|⟨rfl,p⟩|⟨r,hr,hL,p⟩
  · rcases hw with ⟨rfl,l,u⟩|⟨rfl,l,u⟩|⟨rfl,l,u⟩
    · exact early _ _ _ _ _ _ ab bc cd hd n l u p
    · exact moving_or_line _ _ _ _ _ _ ha hb hc hd n l (by linarith) (.inl p)
    · exact moving_or_line _ _ _ _ _ _ ha hb hc hd n l u (.inl p)
  · have h : 82/100 ≤ t ∧ t ≤ 829/1000 := by simpa [band] using hw
    exact moving_or_line _ _ _ _ _ _ ha hb hc hd n h.1 (by linarith [h.2]) (.inr ⟨h.2,p⟩)
  · have nn : barS (row a b c d t) = 1 := by simp only [sq] at n; exact n
    let L := diagSlabL (row a b c d t) r
    have h0 : 0 ≤ L/100 := div_nonneg hL (by norm_num)
    have h2 := chord_range _ _ _ _ t n r hr
    unfold envDiag at p
    rw [nn] at p
    apply from_diag
    rcases hw with ⟨rfl,l,u⟩|⟨rfl,l,u⟩|⟨rfl,l,u⟩
    · exact chord_gap _ _ 1970 46715 _ _ _ _ _ h0 h2 l u
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chord_cancel a b c d t L 1970 46715 V ha hb hc hd p)
    · exact chord_gap _ _ 10882 0 _ _ _ _ _ h0 h2 l u
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chord_cancel a b c d t L 10882 0 V ha hb hc hd p)
    · exact chord_gap _ _ 10400 0 _ _ _ _ _ h0 h2 l u
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chord_cancel a b c d t L 10400 0 V ha hb hc hd p)

#print axioms estimate
#print axioms pair_chamber
end Cube4Maximum.SlabPeak
