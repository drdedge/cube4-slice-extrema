import Offset

namespace Cube4Maximum

/-- The combined length beyond both ends of the good interval is at
most e². Squaring this single bound controls both triangular losses. -/
private theorem overshoot (e t h : ℝ) (he : e ≤ 9/20) (hh : 7/20 ≤ h)
    (ht : 0 ≤ t) (hu : t ≤ 1/10) :
    (max (e+t-h) 0)^2 + (max (e-t-h) 0)^2 ≤ (e^2)^2 := by
  have hs : max (e+t-h) 0 + max (e-t-h) 0 ≤ e^2 := by
    rcases le_total 0 (e-t-h) with hp | hp
    · rw [max_eq_left (by linarith : 0 ≤ e+t-h), max_eq_left hp]
      nlinarith [sq_nonneg (e-9/20)]
    · rw [max_eq_right hp, add_zero]
      exact max_le (by nlinarith [sq_nonneg (e-1/2)]) (sq_nonneg _)
  have hp := le_max_right (e+t-h) 0
  have hm := le_max_right (e-t-h) 0
  nlinarith [mul_nonneg hp hm, pow_le_pow_left₀ (add_nonneg hp hm) hs 2]

set_option maxHeartbeats 500000 in
theorem five_loss (a b c d e t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hde : e ≤ d) (he : 0 < e) (hn : a^2+b^2+c^2+d^2+e^2=1)
    (ht : 0 ≤ t) (hu : t ≤ 1/10) :
    let r := Real.sqrt (1-e^2)
    let h := (Real.sqrt 2-1)*r
    let L := a+b+c+d
    0 < r ∧ r^2 = 1-e^2 ∧ t < h ∧ h < L ∧
      3*((max (e+t-h) 0)^2+(max (e-t-h) 0)^2)/(4*e*(L-h)) < 1-r := by
  intro r h L
  have hd := he.trans_le hde
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have he2 : 5*e^2 ≤ 1 := by
    linarith only [hn, pow_le_pow_left₀ he.le hde 2, pow_le_pow_left₀ hd.le hcd 2,
      pow_le_pow_left₀ hc.le hbc 2, pow_le_pow_left₀ hb.le hab 2]
  have hr : r^2 = 1-e^2 := Real.sq_sqrt (by linarith)
  have hr' : 7/8 ≤ r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have hr0 : 0 < r := by linarith
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hl : 7/5 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hh : 7/20 ≤ h := by
    unfold h
    linarith only [hl, hr', mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr')]
  have hL : r ≤ L := by
    have ha := hb.trans_le hab
    unfold L
    nlinarith only [hn, hr, ha, hb, hc, hd, hr0,
      mul_pos ha hb, mul_pos (add_pos ha hb) hc, mul_pos (add_pos (add_pos ha hb) hc) hd]
  have gap : 2*e ≤ L-h := by
    have hu' : Real.sqrt 2 ≤ 3/2 := by nlinarith
    have : 4*e ≤ L := by unfold L; linarith
    unfold h
    linarith only [this, hL, mul_le_mul_of_nonneg_right hu' hr0.le]
  refine ⟨hr0, hr, by linarith, by linarith, ?_⟩
  have hpos : 0 < L-h := by linarith
  apply (div_lt_iff₀ (by positivity : 0 < 4*e*(L-h))).mpr
  have ho := overshoot e t h (by nlinarith) hh ht hu
  calc
    _ < (e^2/2)*(4*e*(2*e)) := by linarith only [ho, pow_pos he 4]
    _ ≤ (1-r)*(4*e*(L-h)) := by
      have : e^2/2 ≤ 1-r := by linarith only [hr, sq_nonneg (1-r)]
      gcongr
      exact le_trans (by positivity) this

end Cube4Maximum
