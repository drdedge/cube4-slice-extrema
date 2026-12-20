import PairSection
import SlabInt
import LowPositive

namespace Cube4Maximum
open Filter Topology intervalIntegral
set_option maxHeartbeats 1000000

/-- Preserve the strict margin in the third coordinate when the fourth
coordinate or the offset vanishes. -/
private theorem low_closed (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (ht : 0 ≤ t) (hu : 9*t ≤ a+b) :
    let u := 5*(a+b)+2*(c+d)
    let B := (u+5*t)^2+50*(a^2+b^2+c^2+d^2)-2*(5*t)^2
    0 ≤ (960*u - B*48*graphAt a b c d t)*u - 10*c^2 := by
  let s (e : ℝ) := min (t+e) ((a+b)/9-e)
  let f (e : ℝ) := graphAt a b c (max d e) (s e)
  have hb := hc.trans_le hbc
  have cf : Continuous f := by
    unfold f s graphAt
    apply Continuous.div_const
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    simp_rw [width_eq _ _ _ (hb.trans_le hab) hb]
    fun_prop
  let u (e : ℝ) := 5*(a+b)+2*(c+max d e)
  let B (e : ℝ) := (u e+5*s e)^2+50*(a^2+b^2+c^2+(max d e)^2)-2*(5*s e)^2
  let g (e : ℝ) := (960*u e - B e*48*f e)*u e - 10*c^2
  have cg : Continuous g := by unfold g B u s; fun_prop
  have s0 : s 0 = t := by simp only [s, add_zero, sub_zero, min_eq_left (show t ≤ (a+b)/9 by linarith)]
  suffices 0 ≤ g 0 by simpa only [g,B,u,f,s0,max_eq_left hd,add_zero] using this
  apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < (a+b)/9 by linarith))] with e he h₁ h₂
  change 0 < e at he
  change e < c at h₁
  change e < (a+b)/9 at h₂
  exact low_positive _ _ _ (max d e) (s e) hab hbc (max_le hcd h₁.le)
    (he.trans_le (le_max_right _ _)) (lt_min (by positivity) (sub_pos.mpr h₂))
    (by linarith [show s e ≤ (a+b)/9-e from min_le_right _ _])

theorem low_bound (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (ht : 0 ≤ t) (hu : t ≤ 1/9) :
    graphAt a b c d t ≤ 2/(Real.sqrt (2-t^2)+t) ∧
    (graphAt a b c d t = 2/(Real.sqrt (2-t^2)+t) → c=0) := by
  rcases (hd.trans hcd).eq_or_lt with h|hc
  · have ed : d = 0 := by linarith
    subst c d
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at hn
    have hx : unitNormal ![a,b,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using hn
    have bound := (PairSection.low hab hbc hn ht (by linarith)).2.1
    rw [volumeAt_graph _ _ hx,mag_of_sorted _ hab hbc le_rfl le_rfl] at bound
    exact ⟨bound,fun _ => rfl⟩
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have sum : 1 ≤ a+b := by
    nlinarith [mul_le_mul hbc (hbc.trans hab) hc.le hb.le,
      mul_le_mul (hcd.trans hbc) (hcd.trans (hbc.trans hab)) hd hb.le]
  have h := low_closed a b c d t hab hbc hcd hd hc ht (by linarith)
  dsimp only at h
  rw [hn] at h
  let u := 5*(a+b)+2*(c+d)
  let B := (u+5*t)^2+50*1-2*(5*t)^2
  let r := Real.sqrt (2-t^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have pu : 0 < u := by unfold u; positivity
  have sq : r^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
  have bl : 10*u*(r+t) ≤ B := by unfold B; nlinarith [sq_nonneg (u-5*r)]
  suffices graphAt a b c d t < 2/(r+t) from ⟨this.le,fun e => (this.ne e).elim⟩
  by_contra! he
  have hv : 0 < graphAt a b c d t := lt_of_lt_of_le (by positivity) he
  have hm := (div_le_iff₀ (by positivity : 0 < r+t)).mp he
  have neg : 960*u - B*48*graphAt a b c d t ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_right bl hv.le, mul_le_mul_of_nonneg_left hm pu.le]
  exact (not_lt_of_ge h) (sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg neg pu.le).trans_lt
    (by positivity : 0 < 10*c^2)))

#print axioms low_bound
end Cube4Maximum
