import Offset
import Degenerate

namespace Cube4Maximum
noncomputable section
set_option maxHeartbeats 1500000

private theorem gap_small (x c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) (hu : c ≤ 1) :
    0 < c*(7/5*(1-x^2)-4/5*c^2)+3/2*(max (x+c-1) 0)^2 := by
  rcases le_total x (1-c) with h | h
  · have hp : 0 < 7/5*(1-x^2)-4/5*c^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-c-x by linarith) (show 0 ≤ 1-c+x by linarith)]
    exact add_pos_of_pos_of_nonneg (mul_pos hc hp) (by positivity)
  rw [max_eq_left (by linarith : 0 ≤ x+c-1)]
  let w := (x+c-1)/(2*c)
  have he : x = 1-c+2*c*w := by unfold w; field_simp; ring
  have hw : 0 ≤ 14/5-28/5*w+6*w^2 := by nlinarith [sq_nonneg (w-7/15)]
  rw [he]
  convert mul_pos (sq_pos_of_pos hc)
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hw)
      (mul_pos hc (show 0 < 3/5+2/5*w^2 by positivity))) using 1
  ring

private theorem gap_large (x c : ℝ) (hx0 : 0 ≤ x) (hc : 1 ≤ c) (hu : c ≤ 209/100)
    (hs : x+2*c ≤ 9/2) :
    0 < c*(1-17/13*x^2-8/13*c^2)+3/2*((max (x+c-1) 0)^2+(max (c-x-1) 0)^2)
    := by
  have hp : 0 < c*(1-8/13*c^2)+3*(c-1)^2 := by
    have hh : 0 ≤ 8/13*(c^2+209/100*c+(209/100)^2)-3*(c+209/100)+5 := by
      nlinarith [sq_nonneg (c-557/400)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hh]
  have hm : 0 ≤ 3-17/13*c := by linarith
  by_cases hx : 0 ≤ x+c-1
  · rw [max_eq_left hx]
    rcases le_total 0 (c-x-1) with h | h
    · rw [max_eq_left h]
      linarith only [hp,mul_nonneg hm (sq_nonneg x)]
    rw [max_eq_right h]
    have hh : 0 ≤ (3/2-17/13*c)*(x+c-1)+3*(c-1) := by
      rcases le_total 0 (3/2-17/13*c) with h' | h'
      · linarith [mul_nonneg h' hx]
      linarith only [mul_nonneg (neg_nonneg.mpr h') (sub_nonneg.mpr hs),
        sq_nonneg (c-20/17)]
    linarith only [hp,mul_nonneg hm (sq_nonneg (c-1)),
      mul_nonneg (show 0 ≤ x-c+1 by linarith) hh]
  exfalso
  linarith


private theorem gap (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 < c)
    (hn : a^2+b^2+c^2=13) :
    0 < c*(4*a*b-6*(a+b-1))+3/2*((max (a-b+c-1) 0)^2+(max (c-(a-b)-1) 0)^2) := by
  rcases le_total c 1 with h | h
  · have hl : 7/5*(1-(a-b)^2)-4/5*c^2 ≤ 4*a*b-6*(a+b-1) := by
      nlinarith [sq_nonneg (a+b-5)]
    linarith only [mul_le_mul_of_nonneg_left hl hc.le,
      gap_small _ _ (sub_nonneg.mpr hab) hc h,sq_nonneg (max (c-(a-b)-1) 0)]
  have hu : c ≤ 209/100 := by nlinarith
  have hs : a-b+2*c ≤ 9/2 := by
    have : (a+c)^2 ≤ 39/2 := by nlinarith [sq_nonneg (a-2*c)]
    nlinarith
  have hl : 1-17/13*(a-b)^2-8/13*c^2 ≤ 4*a*b-6*(a+b-1) := by
    nlinarith [sq_nonneg (a+b-13/3)]
  linarith only [mul_le_mul_of_nonneg_left hl hc.le,
    gap_large _ _ (sub_nonneg.mpr hab) h hu hs]

private theorem graph_scaled (a b c q : ℝ) (hq : 0 < q)
    (he : graphAt (a/q) (b/q) (c/q) 0 (1/q) = q/3) :
    graphAt a b c 0 1 = 1/3 := by
  have hw (y : ℝ) : width (a/q) (b/q) (-(1/q)+c/q*y) = width a b (-1+c*y) := by
    unfold width
    congr 1
    funext x
    simp only [show -(1/q)+c/q*y+b/q*x = (-1+c*y+b*x)/q by ring,
      abs_div, abs_of_pos hq, div_le_div_iff_of_pos_right hq]
  simp only [graphAt,zero_mul,add_zero,hw] at he ⊢
  rw [← mul_div_assoc,div_div_eq_mul_div] at he
  apply mul_right_cancel₀ hq.ne'
  convert he using 1 <;> ring

private theorem width_one (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    width a b (-1 + t) =
    (ramp 1 (a+b-1+t) - ramp 1 (a-b-1+t) -
     ramp 1 (-a+b-1+t) + ramp 1 (-a-b-1+t))/b := by
  rw [width_eq _ _ _ ha hb]
  simp only [ramp,pow_one]
  ring_nf

private theorem three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    graphAt a b c 0 1 =
      (ramp 2 (a+b+c-1) - ramp 2 (a+b-c-1) -
       ramp 2 (a-b+c-1) + ramp 2 (a-b-c-1) -
       ramp 2 (-a+b+c-1) + ramp 2 (-a+b-c-1) +
       ramp 2 (-a-b+c-1) - ramp 2 (-a-b-c-1))/(8*a*b*c) := by
  simp only [graphAt,zero_mul,add_zero,width_one a b _ ha hb,intervalIntegral.integral_const,
    smul_eq_mul]
  simp (disch := apply Continuous.intervalIntegrable; unfold ramp; fun_prop) only
    [intervalIntegral.integral_div,intervalIntegral.integral_sub,intervalIntegral.integral_add,
     integrate_ramp 1 (by decide) c _ hc]
  norm_num
  ring_nf


private theorem ordered_scaled (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2 = 13) (he : graphAt a b c 0 1 = 1/3) :
    a = 3 ∧ b = 2 ∧ c = 0 := by
  have ha1 : 1 < a := by nlinarith
  have ha : 0 < a := by linarith
  by_cases hp : b+c+1 ≤ a
  · have hw (y : ℝ) (hy : y ∈ Set.uIcc (-1:ℝ) 1) : width a b (-1+c*y) = 2 := by
      unfold width
      rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
      have hh : (∫ x in (-1:ℝ)..1, if |-1+c*y+b*x| ≤ a then (1:ℝ) else 0)
          = ∫ _x in (-1:ℝ)..1, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
        apply ite_eq_left
        rw [abs_le]
        obtain ⟨hy₁,hy₂⟩ := hy
        obtain ⟨hx₁,hx₂⟩ := hx
        have hb := hc.trans hbc
        constructor <;> nlinarith
      rw [hh]
      norm_num
    have hh : (∫ y in (-1:ℝ)..1, width a b (-1+c*y)) = ∫ _y in (-1:ℝ)..1, (2:ℝ) :=
      intervalIntegral.integral_congr hw
    norm_num [graphAt,hh] at he
    field_simp at he
    have ha3 : a = 3 := by linarith
    have hb2 : b = 2 := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hbc)]
    exact ⟨ha3,hb2,by linarith⟩
  have hb : 0 < b := by linarith
  rcases hc.eq_or_lt with h | h
  · subst c
    have hw := width_one a b 0 ha hb
    simp only [add_zero] at hw
    simp only [graphAt,zero_mul,add_zero,hw,intervalIntegral.integral_const,smul_eq_mul,
      ramp,pow_one,max_eq_left (show 0 ≤ a+b-1 by linarith),
      max_eq_right (show a-b-1 ≤ 0 by linarith),max_eq_right (show -a+b-1 ≤ 0 by linarith),
      max_eq_right (show -a-b-1 ≤ 0 by linarith)] at he
    field_simp at he
    exfalso
    nlinarith [sq_nonneg (a+b-5)]
  rw [three a b c ha hb h] at he
  simp only [ramp,max_eq_left (show 0 ≤ a+b+c-1 by linarith),
    max_eq_left (show 0 ≤ a+b-c-1 by linarith),max_eq_right (show a-b-c-1 ≤ 0 by linarith),
    max_eq_right (show -a+b-c-1 ≤ 0 by linarith),max_eq_right (show -a-b+c-1 ≤ 0 by linarith),
    max_eq_right (show -a-b-c-1 ≤ 0 by linarith),show -a+b+c-1 = c-(a-b)-1 by ring] at he
  field_simp at he
  exfalso
  linarith only [he,gap a b c hab hbc h hn]

theorem ordered_max_zero (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2+(0:ℝ)^2=1)
    (he : graphAt a b c 0 (1/Real.sqrt 13) = Real.sqrt 13/3) :
    a=3/Real.sqrt 13 ∧ b=2/Real.sqrt 13 ∧ c=0 := by
  let q := Real.sqrt 13
  have hq : 0 < q := by unfold q; positivity
  have hn' : (a*q)^2+(b*q)^2+(c*q)^2=13 := by
    simp only [mul_pow,show q^2=13 from Real.sq_sqrt (by norm_num)]
    linarith
  have he' := graph_scaled (a*q) (b*q) (c*q) q hq (by
    simpa only [mul_div_cancel_right₀ _ hq.ne'] using he)
  obtain ⟨ha,hb,hc'⟩ := ordered_scaled _ _ _ (mul_le_mul_of_nonneg_right hab hq.le)
    (mul_le_mul_of_nonneg_right hbc hq.le) (mul_nonneg hc hq.le) hn' he'
  exact ⟨(eq_div_iff hq.ne').mpr ha,(eq_div_iff hq.ne').mpr hb,
    (mul_eq_zero.mp hc').resolve_right hq.ne'⟩

#print axioms ordered_max_zero
end
end Cube4Maximum
