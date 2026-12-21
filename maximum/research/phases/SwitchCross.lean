import RestBound

namespace Cube4Maximum.Switch
open Set
noncomputable section
def pair (t : ℝ) := Real.sqrt 2*t-t^2/2
def triple (t : ℝ) := 1-Real.sqrt 3*(Real.sqrt 3-t)^3/8
def diag (t : ℝ) := 1-(2-t)^4/12
end
set_option maxHeartbeats 1500000

private theorem switch (f g : ℝ → ℝ) (a b : ℝ) (ab : a < b)
    (fa : f a < g a) (fb : g b < f b) (cont : Continuous (fun t => f t - g t))
    (sec : ∀ s ∈ Ioo a b, ∀ t ∈ Icc (101/100 : ℝ) (11/10),
      ∃ k : ℝ, 0 < k ∧ f t-g t-(f s-g s) = (t-s)*k) :
    ∃ s ∈ Ioo a b, ∀ t ∈ Icc (101/100 : ℝ) (11/10), (f t ≤ g t ↔ t ≤ s) ∧ (g t ≤ f t ↔ s ≤ t) := by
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
    14142135623730950/10000000000000000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14142135623730951/10000000000000000 ∧
    17320508075688772/10000000000000000 < Real.sqrt 3 ∧ Real.sqrt 3 < 17320508075688773/10000000000000000 := by
  have s2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [Real.sqrt_nonneg 3,Real.sqrt_nonneg 2]

private theorem expand (t : ℝ) :
    triple t = (-1+9*Real.sqrt 3*t-9*t^2+Real.sqrt 3*t^3)/8 := by
  unfold triple
  linear_combination (- (Real.sqrt 3^2 + 3 -3*Real.sqrt 3*t+3*t^2)/8) *
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem sec_bounds {x y : ℝ} (a : 0 ≤ x) (b : x ≤ 1/10)
    (c : 0 ≤ y) (d : y ≤ 1/10) :
    x+y ≤ 1/5 ∧ x^2+x*y+y^2 ≤ 3/100 := by
  constructor
  · linarith
  · nlinarith [mul_le_mul b d c (by norm_num : (0:ℝ) ≤ 1/10)]

theorem pair_cross :
    ∃ s ∈ Ioo (10129201884/10000000000 : ℝ) (10129201885/10000000000), ∀ t ∈ Icc (101/100 : ℝ) (11/10),
      (pair t ≤ triple t ↔ t ≤ s) ∧ (triple t ≤ pair t ↔ s ≤ t) := by
  obtain ⟨p,q,r,u⟩ := roots
  apply switch _ _ _ _ (by norm_num)
  · rw [expand]; unfold pair; linarith
  · rw [expand]; unfold pair; linarith
  · unfold pair triple; fun_prop
  rintro s ⟨l,h⟩ t ⟨a,b⟩
  let x := s-1
  let y := t-1
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y; linarith
  obtain ⟨m,n⟩ := sec_bounds hx (by unfold x; linarith) hy (by unfold y; linarith)
  refine ⟨Real.sqrt 2+5/4-3*Real.sqrt 3/2+(5/8-3*Real.sqrt 3/8)*(x+y)-Real.sqrt 3/8*(x^2+x*y+y^2),?_,?_⟩
  · have j : 0 ≤ x^2+x*y+y^2 := by positivity
    linarith only [p,u,m,n,mul_nonneg (show 0 ≤ 1/40+(5/8-3*Real.sqrt 3/8) by linarith) (add_nonneg hx hy),
      mul_nonneg (show 0 ≤ 1/4-Real.sqrt 3/8 by linarith) j]
  · rw [expand,expand]; unfold pair x y; ring

theorem triple_cross :
    ∃ s ∈ Ioo (10995249689/10000000000 : ℝ) (10995249690/10000000000), ∀ t ∈ Icc (101/100 : ℝ) (11/10),
      (triple t ≤ diag t ↔ t ≤ s) ∧ (diag t ≤ triple t ↔ s ≤ t) := by
  obtain ⟨p,q,r,u⟩ := roots
  apply switch _ _ _ _ (by norm_num)
  · rw [expand]; unfold diag; linarith
  · rw [expand]; unfold diag; linarith
  · unfold triple diag; fun_prop
  rintro s ⟨l,h⟩ t ⟨a,b⟩
  let x := s-1
  let y := t-1
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y; linarith
  obtain ⟨m,n⟩ := sec_bounds hx (by unfold x; linarith) hy (by unfold y; linarith)
  refine ⟨3*Real.sqrt 3/2-31/12+(3*Real.sqrt 3/8-5/8)*(x+y)+(Real.sqrt 3/8-1/3)*(x^2+x*y+y^2)+(x^3+x^2*y+x*y^2+y^3)/12,?_,?_⟩
  · have j : 0 ≤ x^2+x*y+y^2 := by positivity
    linarith only [r, mul_nonneg (show 0 ≤ 3*Real.sqrt 3/8-5/8 by linarith) (add_nonneg hx hy),
      mul_nonneg (show 0 ≤ 1/8+(Real.sqrt 3/8-1/3) by linarith) j,n,
      show 0 ≤ x^3+x^2*y+x*y^2+y^3 by positivity]
  · rw [expand,expand]; unfold diag x y; ring

#print axioms pair_cross
#print axioms triple_cross
end Cube4Maximum.Switch
