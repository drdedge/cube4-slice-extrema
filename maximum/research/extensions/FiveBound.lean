import Minimum
import SlabInt
import Interpolate

namespace Cube4Maximum
open intervalIntegral

/-- Simultaneous rescaling of normal and offset preserves the integration
region. Only the graph denominator changes. -/
theorem graphAt_div (a b c d t r : ℝ) (hr : 0 < r) :
    graphAt (a/r) (b/r) (c/r) (d/r) (t/r) = r * graphAt a b c d t := by
  have hw (z y : ℝ) : width (a/r) (b/r) (-(t/r)+d/r*z+c/r*y) =
      width a b (-t+d*z+c*y) := by
    unfold width
    congr 1
    funext x
    simp only [show -(t/r)+d/r*z+c/r*y+b/r*x = (-t+d*z+c*y+b*x)/r by ring,
      abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr]
  simp only [graphAt, hw]
  rw [← mul_div_assoc, div_div_eq_mul_div]
  ring

theorem graphAt_abs (a b c d s : ℝ) :
    graphAt a b c d |s| = graphAt a b c d s := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, graphAt_neg]

/-- Uniform lower estimate inside the first minimum interval, continued
linearly using the cubic interpolation bound up to the support vertex. -/
theorem graph_lower (a b c d r h L s : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (hr : 0 < r) (hn : a^2+b^2+c^2+d^2 = r^2)
    (hh : h = (Real.sqrt 2-1)*r) (hl : L = a+b+c+d) (hlt : h < L) :
    1 - 3 * max (|s|-h) 0 / (L-h) ≤ r * graphAt a b c d s := by
  subst L
  have hc := hd.le.trans hcd
  have hb := hc.trans hbc
  have ha := hd.trans_le (hcd.trans (hbc.trans hab))
  have base : 1 ≤ r * graphAt a b c d h := by
    rw [← graphAt_div _ _ _ _ _ _ hr, hh, mul_div_cancel_right₀ _ hr.ne']
    apply endpoint_min
    · exact div_le_div_of_nonneg_right hab hr.le
    · exact div_le_div_of_nonneg_right hbc hr.le
    · exact div_le_div_of_nonneg_right hcd hr.le
    · positivity
    · simp only [div_pow, ← add_div, hn, div_self (by positivity : r^2 ≠ 0)]
  rw [← graphAt_abs a b c d s]
  rcases le_total |s| h with lo|hi
  · rw [max_eq_right (sub_nonpos.mpr lo), mul_zero, zero_div, sub_zero]
    exact base.trans (mul_le_mul_of_nonneg_left
      (graphAt_mono _ _ _ _ _ _ ha hb hc hd.le hbc hcd (abs_nonneg _) lo) hr.le)
  rw [max_eq_left (sub_nonneg.mpr hi)]
  have den := sub_pos.mpr hlt
  rcases le_total |s| (a+b+c+d) with hu|hu
  · let u := (a+b+c+d-|s|)/(a+b+c+d-h)
    have un : 0 ≤ u := div_nonneg (sub_nonneg.mpr hu) den.le
    have e : 1 - 3 * (|s|-h) / (a+b+c+d-h) = 3*u-2 := by
      unfold u
      field_simp
      ring
    rw [e]
    calc
      _ ≤ u^3 := by nlinarith [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u+2 by positivity)]
      _ ≤ u^3 * (r * graphAt a b c d h) := le_mul_of_one_le_right (by positivity) base
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (graphAt_interpolate _ _ _ _ _ _ ha hlt hi hu) hr.le
  · apply le_trans _ (mul_nonneg hr.le (graphAt_nonneg _ _ _ _ _ ha.le))
    rw [sub_nonpos, le_div_iff₀ den]
    linarith

#print axioms graph_lower
end Cube4Maximum
