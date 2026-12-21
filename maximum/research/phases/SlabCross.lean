import Pair

namespace Cube4Maximum.SlabPeak
open Set
set_option maxHeartbeats 1000000

noncomputable section
def pair (t : ℝ) := Real.sqrt 2*t-t^2/2
def diag (t : ℝ) := 4*t/3-2*t^3/3+t^4/4
def moving (t : ℝ) := (1+t^2)/2
end

private theorem crossing (f g : ℝ → ℝ) (a b l u : ℝ) (ab : a < b)
    (fa : f a < g a) (fb : g b < f b) (cont : Continuous (fun t => f t - g t))
    (sec : ∀ s ∈ Ioo a b, f s = g s → ∀ t ∈ Icc l u,
      ∃ k : ℝ, 0 < k ∧ f t-g t = (t-s)*k) :
    ∃ s ∈ Ioo a b, ∀ t ∈ Icc l u, (f t ≤ g t ↔ t ≤ s) ∧ (g t ≤ f t ↔ s ≤ t) := by
  obtain ⟨s,⟨w,h⟩,e⟩ := intermediate_value_Icc ab.le cont.continuousOn
    (show (0:ℝ) ∈ _ from ⟨sub_nonpos.mpr fa.le,sub_nonneg.mpr fb.le⟩)
  change f s-g s=0 at e
  have hs : s ∈ Ioo a b := ⟨w.lt_of_ne (by rintro rfl; linarith),
    h.lt_of_ne (by rintro rfl; linarith)⟩
  refine ⟨s,hs,fun t ht => ?_⟩
  obtain ⟨k,hk,eq⟩ := sec s hs (sub_eq_zero.mp e) t ht

  constructor <;> constructor <;> intro h <;> nlinarith only [h,hk,eq]

theorem early_cross :
    ∃ s ∈ Ioo (2220040132/10000000000 : ℝ) (2220040133/10000000000),
      ∀ t ∈ Icc (5/29 : ℝ) (23/100), (diag t ≤ pair t ↔ t ≤ s) ∧ (pair t ≤ diag t ↔ s ≤ t) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have l : 1414213562373/1000000000000 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have u : Real.sqrt 2 < 1414213562374/1000000000000 := by nlinarith
  apply crossing _ _ _ _ _ _ (by norm_num)
  · unfold diag pair; linarith
  · unfold diag pair; linarith
  · unfold diag pair; fun_prop
  rintro s ⟨h₁,h₂⟩ e t ⟨a,b⟩
  refine ⟨t*(1/2-2*(s+t)/3+(s^2+s*t+t^2)/4),?_,?_⟩
  · exact mul_pos (by linarith) (by nlinarith [sq_nonneg (s+t)])
  · unfold diag pair at e ⊢
    apply mul_left_cancel₀ (show s ≠ 0 by linarith)
    linear_combination t*e

theorem late_cross :
    ∃ s ∈ Ioo (8289090603/10000000000 : ℝ) (8289090604/10000000000),
      ∀ t ∈ Icc (82/100 : ℝ) (Real.sqrt (9/10)),
        (moving t ≤ diag t ↔ t ≤ s) ∧ (diag t ≤ moving t ↔ s ≤ t) := by
  apply crossing _ _ _ _ _ _ (by norm_num)
  · norm_num [moving,diag]
  · norm_num [moving,diag]
  · unfold moving diag; fun_prop
  rintro s ⟨h₁,h₂⟩ e t ⟨a,b⟩
  let x := 1-s
  let y := 1-t
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by
    unfold y
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9/10)]
  have h : x+y ≤ 36/100 := by unfold x y; linarith
  refine ⟨2/3-(x+y)-(x^2+x*y+y^2)/3+(x^3+x^2*y+x*y^2+y^3)/4,?_,?_⟩
  · nlinarith only [h,pow_le_pow_left₀ (add_nonneg hx hy) h 2,mul_nonneg hx hy,
      show 0 ≤ x^3+x^2*y+x*y^2+y^3 by positivity]
  · unfold moving diag at e ⊢
    unfold x y
    linear_combination e

#print axioms early_cross
#print axioms late_cross
end Cube4Maximum.SlabPeak
