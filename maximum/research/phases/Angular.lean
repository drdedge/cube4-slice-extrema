import Ramp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

namespace Cube4Maximum
open Real Filter Set Topology

/-- The wall term has zero derivative, so either neighbouring active set works. -/
theorem hasDerivAt_ramp (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (ramp (n+1)) ((n+1:ℝ)*ramp n x) x := by
  have pos := (hasDerivAt_id' x).pow (n+1)
  have neg := hasDerivAt_const x (0:ℝ)
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp only [ramp,max_eq_right h.le,zero_pow hn.ne',mul_zero]
    apply neg.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [ramp,max_eq_right (le_of_lt hy)]
  · have l : HasDerivWithinAt (ramp (n+1)) 0 (Iic 0) 0 := by
      apply neg.hasDerivWithinAt.congr
      · intro y hy; simp [ramp,max_eq_right (mem_Iic.mp hy)]
      · simp [ramp]
    have r : HasDerivWithinAt (ramp (n+1)) 0 (Ici 0) 0 := by
      apply (pos.hasDerivWithinAt.congr_deriv ?_).congr
      · intro y hy; simp [ramp,max_eq_left (mem_Ici.mp hy)]
      · simp [ramp]
      · simp [hn.ne']
    simpa [ramp,hn.ne'] using l.union r
  · have hp : HasDerivAt (fun y : ℝ => y^(n+1)) ((n+1:ℝ)*ramp n x) x := by
      simp [ramp,max_eq_left h.le] at pos ⊢
      exact pos
    apply hp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [ramp,max_eq_left (le_of_lt hy)]

private theorem turn_deriv (a b : ℝ) (hb : 0 < b) :
    let u := fun t : ℝ => a+b*t
    let v := fun t => √(b^2+a^2-(u t)^2)
    HasDerivAt u b 0 ∧ HasDerivAt v (-a) 0 := by
  intro u v
  have du : HasDerivAt u b 0 := by
    simpa [u] using ((hasDerivAt_id' (0:ℝ)).const_mul b).const_add a
  have dv : HasDerivAt v (-a) 0 := by
    apply (((du.pow 2).const_sub (b^2+a^2)).sqrt (by simp [u,hb.ne'])).congr_deriv
    simp [u,sqrt_sq hb.le]
    field_simp
  exact ⟨du,dv⟩

/-- Rotate two positive coordinates, keeping every other coordinate fixed.
The factor k absorbs the remaining denominator, including its sign. -/
theorem angular (a b k A B : ℝ) (f : ℝ → ℝ → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0)
    (df : HasDerivAt (fun t => f (a+b*t) (√(b^2+a^2-(a+b*t)^2))) (b*A-a*B) 0)
    (ext : IsLocalExtrOn (fun x : ℝ × ℝ => f x.1 x.2/(k*x.1*x.2))
      {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1^2+x.2^2=a^2+b^2} (a,b)) :
    b^2*(a*A-f a b)-a^2*(b*B-f a b)=0 := by
  let u := fun t : ℝ => a+b*t
  let v := fun t => √(b^2+a^2-(u t)^2)
  obtain ⟨du,dv⟩ := turn_deriv a b hb
  let g := fun t => (u t,v t)
  have hg : g 0 = (a,b) := by simp [g,u,v,sqrt_sq hb.le]
  have lim : Tendsto g (𝓝 0) (𝓝[{x | 0 < x.1 ∧ 0 < x.2 ∧ x.1^2+x.2^2=a^2+b^2}] (a,b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · rw [← hg]
      exact du.continuousAt.prodMk_nhds dv.continuousAt
    have w := ((du.pow 2).const_sub (b^2+a^2)).continuousAt
    filter_upwards [du.continuousAt.eventually (lt_mem_nhds (show 0 < u 0 by simpa [u] using ha)),
      w.eventually (lt_mem_nhds (show 0 < b^2+a^2-u 0^2 by simp [u]; positivity))] with t ht ht'
    change 0 < b^2+a^2-u t^2 at ht'
    refine ⟨ht,sqrt_pos.mpr ht',?_⟩
    simp only [g,v,sq_sqrt ht'.le]
    ring
  have he : IsLocalExtr (fun t => f (u t) (v t)/(k*u t*v t)) 0 := by
    exact IsExtrFilter.comp_of_tendsto (g := g) (f := fun x : ℝ × ℝ => f x.1 x.2/(k*x.1*x.2)) (by rw [hg]; exact ext) lim
  have h := he.hasDerivAt_eq_zero (df.div ((du.const_mul k).mul dv)
    (by simp [u,v,sqrt_sq hb.le,hk,ha.ne',hb.ne']))
  simp [u,v,sqrt_sq hb.le,hk,ha.ne',hb.ne',div_eq_zero_iff] at h
  apply mul_left_cancel₀ hk
  linear_combination h

theorem angular_three (a b c A B C N : ℝ) (hb : 0 < b)
    (ab : b^2*(a*A-N)-a^2*(b*B-N)=0) (bc : c^2*(b*B-N)-b^2*(c*C-N)=0) :
    ∃ m, a*A-N=m*a^2 ∧ b*B-N=m*b^2 ∧ c*C-N=m*c^2 := by
  refine ⟨(b*B-N)/b^2, ?_, by field_simp, ?_⟩
  · field_simp
    linear_combination ab
  · field_simp
    linear_combination -bc

/-- With any other coordinates fixed, all signed terms reduce to affine
functions of the rotating pair. The shift includes the fixed offset. -/
theorem angular_signed {ι : Type*} (s : Finset ι) (w p q r : ι → ℝ)
    (n : ℕ) (hn : 0 < n) (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) :
    let f := fun x y => ∑ i ∈ s, w i * ramp (n+1) (p i*x+q i*y+r i)
    let grad := fun z : ι → ℝ => ∑ i ∈ s, w i * ((n+1:ℝ)*ramp n (p i*a+q i*b+r i)) * z i
    IsLocalExtrOn (fun x : ℝ × ℝ => f x.1 x.2/(k*x.1*x.2))
      {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1^2+x.2^2=a^2+b^2} (a,b) →
    b^2*(a*grad p-f a b)-a^2*(b*grad q-f a b)=0 := by
  intro f grad ext
  refine angular a b k _ _ f ha hb hk ?_ ext
  obtain ⟨du,dv⟩ := turn_deriv a b hb
  unfold f grad
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have dl := ((du.const_mul (p i)).add (dv.const_mul (q i))).add_const (r i)
  apply (((hasDerivAt_ramp n hn _).comp 0 dl).const_mul (w i)).congr_deriv
  simp [sqrt_sq hb.le]
  ring

#print axioms angular_signed
#print axioms angular
#print axioms hasDerivAt_ramp
end Cube4Maximum
