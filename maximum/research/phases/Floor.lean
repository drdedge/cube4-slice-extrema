import DeepSlab
import SlabFormula

namespace Cube4Maximum.Floor
open Subdivision MeasureTheory Filter Topology
set_option maxHeartbeats 2000000

noncomputable def cap (a b c d t : ℝ) := (a+b+c+d-t)^4 / (a*b*c*d)

/-- Averaging two squared coefficients strictly improves a positive cap
unless the coefficients already agree. -/
private theorem smooth (a b c d r t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (rs : 2*r^2=a^2+b^2)
    (wa : a+b+c+d-t ≤ 2*a) (wb : a+b+c+d-t ≤ 2*b)
    (h : t < a+b+c+d) :
    cap a b c d t ≤ cap r r c d t ∧ (cap a b c d t = cap r r c d t → a=b) ∧
    t < r+r+c+d := by
  let w := a+b+c+d-t
  let u := 2*r-a-b
  have hw : 0 < w := sub_pos.mpr h
  change w ≤ 2*a at wa
  change w ≤ 2*b at wb
  have hu : 0 ≤ u := by unfold u; nlinarith [sq_nonneg (a-b)]
  have post : r+r+c+d-t = w+u := by unfold w u; ring
  refine ⟨?_,?_,sub_pos.mp (post.symm ▸ add_pos_of_pos_of_nonneg hw hu)⟩
  all_goals
    by_cases eq : a=b
    · have er : r=a := by nlinarith
      simp [er,eq]
    have up : 0 < u := by unfold u; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr eq)]
    have bound : (2*r+a+b)*w ≤ 8*a*b := by
      rcases le_total a b with ab | ba
      · have z : 2*r+a+b ≤ 4*b := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right z hw.le, mul_le_mul_of_nonneg_left wa hb.le]
      · have z : 2*r+a+b ≤ 4*a := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right z hw.le, mul_le_mul_of_nonneg_left wb ha.le]
    have gain : w*r*r ≤ (w+4*u)*a*b := by
      have id : 2*(r*r-a*b) = u*(2*r+a+b) := by unfold u; nlinarith
      linarith only [congrArg (fun z => z*w) id, mul_le_mul_of_nonneg_right bound up.le]
    have strict : cap a b c d t < cap r r c d t := by
      unfold cap
      rw [post, div_lt_div_iff₀ (by positivity) (by positivity)]
      change w^4*(r*r*c*d) < _
      linarith only [mul_le_mul_of_nonneg_right gain (show 0 ≤ w^3*c*d by positivity),
        show 0 < (6*w^2*u^2+4*w*u^3+u^4)*a*b*c*d by positivity]
    first | exact strict.le | exact fun e => (strict.ne e).elim


theorem best (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hd : 0 < d)
    (n : a^2+b^2+c^2+d^2=1) (ht : 5/3 ≤ t) (h : t < a+b+c+d) (low : a+b+c-d ≤ t) :
    cap a b c d t ≤ 16*(2-t)^4 ∧ (cap a b c d t = 16*(2-t)^4 →
      a=1/2 ∧ b=1/2 ∧ c=1/2 ∧ d=1/2) := by
  let r := Real.sqrt ((a^2+b^2)/2)
  let q := Real.sqrt ((c^2+d^2)/2)
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have hr : 0 < r := by unfold r; positivity
  have hq : 0 < q := by unfold q; positivity
  have rs : 2*r^2=a^2+b^2 := by unfold r; rw [Real.sq_sqrt (by positivity)]; ring
  have qs : 2*q^2=c^2+d^2 := by unfold q; rw [Real.sq_sqrt (by positivity)]; ring
  have U : a+b ≤ 17/12 := by nlinarith [sq_nonneg (a-b)]
  have V : q ≤ c := by nlinarith
  have W : 2*r ≤ 17/12 := by nlinarith
  have L : c+d ≤ 2*q := by nlinarith [sq_nonneg (c-d)]
  obtain ⟨l₁,e₁,h₁⟩ := smooth c d a b q t hc hd ha hb hq qs (by linarith) (by linarith) (by linarith)
  obtain ⟨l₂,e₂,h₂⟩ := smooth a b q q r t ha hb hq hq hr rs (by linarith) (by linarith) (by linarith)
  obtain ⟨l₃,e₃,h₃⟩ := smooth r q r q (1/2) t hr hq hr hq (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨l₄,_,_⟩ := smooth r q (1/2) (1/2) (1/2) t hr hq (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show cap c d a b t = cap a b c d t by unfold cap; ring,
    show cap q q a b t = cap a b q q t by unfold cap; ring] at l₁ e₁
  rw [show cap r r q q t = cap r q r q t by unfold cap; ring] at l₂
  rw [show cap r q (1/2) (1/2) t = cap (1/2) (1/2) r q t by unfold cap; ring,
    show cap (1/2) (1/2) (1/2) (1/2) t = 16*(2-t)^4 by unfold cap; ring] at l₄
  refine ⟨l₁.trans (l₂.trans (l₃.trans l₄)),fun eq => ?_⟩
  rw [show cap r r q q t = cap r q r q t by unfold cap; ring] at e₂
  have A := e₂ (by linarith)
  have B := e₁ (by linarith)
  have rq := e₃ (by linarith)
  subst b d
  have eqs : a^2 = c^2 := by rw [rq] at rs; linarith
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

end Cube4Maximum.Floor
