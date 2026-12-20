import SlabNear

namespace Cube4Maximum

set_option maxHeartbeats 1200000

/-- The two exceptional closed chambers at the first slab minimum transition. -/
theorem min_near (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (ht : t = 2*(Real.sqrt 2-1))
    (hw : t ≤ a-b-c-d ∨ (a-b+c+d ≤ t ∧ t ≤ a+b-c-d)) :
    t ≤ slabAt ![a,b,c,d] t ∧
    (slabAt ![a,b,c,d] t = t → b = 0 ∨ (a = b ∧ c = 0 ∧ d = 0)) := by
  let r := Real.sqrt 2
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  change t = 2*(r-1) at ht
  have rl : 14142/10000 < r := by nlinarith only [hr,hr0]
  have ru : r < 14143/10000 := by nlinarith only [hr,hr0]
  have tp : 0 < t := by linarith
  have cb := hd.trans hcd
  have bb := cb.trans hbc
  rcases hw with h|⟨hl,hu⟩
  · have ha : 0 < a := by linarith
    rw [slab_plateau a b c d t hab hbc hcd hd hn tp.le h]
    have au : a ≤ 1 := by nlinarith only [hn,sq_nonneg b,sq_nonneg c,sq_nonneg d]
    refine ⟨(le_div_iff₀ ha).2 (by nlinarith only [tp,au]), fun e => Or.inl ?_⟩
    have ae : a = 1 := by
      apply mul_left_cancel₀ tp.ne'
      linarith [(div_eq_iff ha.ne').1 e]
    nlinarith only [hn,ae,sq_nonneg c,sq_nonneg d]
  have hb : 0 < b := by
    by_contra! he
    have ha : a = t := by linarith
    rw [ha, show b = 0 by linarith, show c = 0 by linarith, show d = 0 by linarith] at hn
    linarith [mul_self_le_mul_self tp.le (show t ≤ 83/100 by linarith)]
  rw [slab_chamber a b c d t hab hbc hcd hd hn hb hl hu]
  have su : a+b ≤ r := by nlinarith only [hn,hr,hr0,sq_nonneg (a-b),sq_nonneg c,sq_nonneg d]
  have sl : 114/100 ≤ a+b := by
    by_contra! hs
    have w : 2*(c+d) ≤ t := by linarith
    have hq : (a-b)^2+2*(c^2+d^2) ≤ t^2 := by
      linarith only [mul_nonneg (show 0 ≤ t-(a-b) - (c+d) by linarith)
        (show 0 ≤ t+(a-b) - (c+d) by linarith),
        mul_nonneg (show 0 ≤ 2*t-3*(c+d) by linarith) (add_nonneg cb hd),mul_nonneg cb hd]
    have s2 := mul_self_le_mul_self (show 0 ≤ a+b by linarith) hs.le
    have t2 := mul_self_le_mul_self tp.le (show t ≤ 83/100 by linarith)
    linarith only [hq, hn, s2, t2]
  have coeff : 0 < (2*t-1)*(a+b+r)-2*t := by
    have w := mul_le_mul (show 656/1000 ≤ 2*t-1 by linarith)
      (show 255/100 ≤ a+b+r by linarith) (by norm_num) (by linarith)
    linarith
  have p := mul_nonneg (sub_nonneg.mpr su) coeff.le
  have q := mul_nonneg (show 0 ≤ 5/3-2*t by linarith)
    (add_nonneg (sq_nonneg c) (sq_nonneg d))
  have eq : 4*a*b*(1-t)-((a+b-t)^2+(c^2+d^2)/3) =
      (r-(a+b))*((2*t-1)*(a+b+r)-2*t)+(5/3-2*t)*(c^2+d^2) := by
    rw [ht]
    linear_combination (4*r-6)*hn + (5-4*r)*hr
  have pos : 0 < 4*a*b := by have := hb.trans_le hab; positivity
  constructor
  · rw [le_sub_comm, div_le_iff₀ pos]
    linarith
  · intro e
    have z := (div_eq_iff pos.ne').mp (show ((a+b-t)^2+(c^2+d^2)/3)/(4*a*b) = 1-t by linarith)
    have sa : a+b = r := by
      by_contra ne
      linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne su ne)) coeff]
    have w : (a+b)^2 = 2 := by rw [sa,hr]
    right
    have v : (a-b)^2+2*c^2+2*d^2 = 0 := by linarith
    exact ⟨by nlinarith only [v,sq_nonneg c,sq_nonneg d],
      by nlinarith only [v,sq_nonneg (a-b),sq_nonneg d],
      by nlinarith only [v,sq_nonneg (a-b),sq_nonneg c]⟩

end Cube4Maximum

