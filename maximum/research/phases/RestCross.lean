import RestBound

namespace Cube4Maximum.RestMin
open Set
set_option maxHeartbeats 1500000

private theorem switch (f g : ℝ → ℝ) (a b : ℝ) (ab : a < b)
    (fa : f a < g a) (fb : g b < f b) (cont : Continuous (fun t => f t - g t))
    (sec : ∀ s ∈ Ioo a b, ∀ t ∈ Icc (16/25 : ℝ) 1,
      ∃ k : ℝ, 0 < k ∧ f t-g t-(f s-g s) = (t-s)*k) :
    ∃ s ∈ Ioo a b, ∀ t ∈ Icc (16/25 : ℝ) 1, (f t ≤ g t ↔ t ≤ s) ∧ (g t ≤ f t ↔ s ≤ t) := by
  obtain ⟨s,⟨l,h⟩,e⟩ := intermediate_value_Icc ab.le cont.continuousOn
    (show (0:ℝ) ∈ _ from ⟨sub_nonpos.mpr fa.le,sub_nonneg.mpr fb.le⟩)
  change f s-g s=0 at e
  have hs : s ∈ Ioo a b := ⟨l.lt_of_ne (by rintro rfl; linarith),
    h.lt_of_ne (by rintro rfl; linarith)⟩
  refine ⟨s,hs,fun t ht => ?_⟩
  obtain ⟨k,hk,eq⟩ := sec s hs t ht
  rw [e,sub_zero] at eq
  constructor <;> constructor <;> intro h <;> nlinarith only [h,hk,eq]

private theorem roots :
    14142135/10000000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14142136/10000000 ∧
    17320508/10000000 < Real.sqrt 3 ∧ Real.sqrt 3 < 17320509/10000000 := by
  have s2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [Real.sqrt_nonneg 3,Real.sqrt_nonneg 2]

theorem pair_cross :
    ∃ s ∈ Ioo (16/25 : ℝ) (641/1000), ∀ t ∈ Icc (16/25 : ℝ) 1,
      (pair t ≤ triple t ↔ t ≤ s) ∧ (triple t ≤ pair t ↔ s ≤ t) := by
  obtain ⟨p,q,r,u⟩ := roots
  apply switch _ _ _ _ (by norm_num)
  · unfold pair triple; linarith
  · unfold pair triple; linarith
  · unfold pair triple; fun_prop
  rintro s ⟨l,h⟩ t ⟨a,b⟩
  refine ⟨5/4-3*Real.sqrt 3*(s+t)/8,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr u.le) (show 0 ≤ s+t by linarith)]
  · unfold pair triple; ring

theorem triple_cross :
    ∃ s ∈ Ioo (814/1000 : ℝ) (815/1000), ∀ t ∈ Icc (16/25 : ℝ) 1,
      (triple t ≤ diag t ↔ t ≤ s) ∧ (diag t ≤ triple t ↔ s ≤ t) := by
  obtain ⟨_,_,r,u⟩ := roots
  apply switch _ _ _ _ (by norm_num)
  · unfold triple diag; linarith
  · unfold triple diag; linarith
  · unfold triple diag; fun_prop
  rintro s ⟨l,h⟩ t ⟨a,b⟩
  refine ⟨(2+3*Real.sqrt 3/8)*(s+t)-(t^2+s*t+s^2)-9/4,?_,?_⟩
  · nlinarith only [a,b,l,h,mul_nonneg (sub_nonneg.mpr r.le) (show 0 ≤ s+t by linarith),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ t by linarith),
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ s by linarith)]
  · unfold triple diag; ring

#print axioms pair_cross
#print axioms triple_cross
end Cube4Maximum.RestMin
