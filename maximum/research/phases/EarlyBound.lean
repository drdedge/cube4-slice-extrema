import PairSection
import SlabInt
import EarlyPositive

namespace Cube4Maximum
open Filter Topology intervalIntegral
set_option maxHeartbeats 1300000

private theorem weighted (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) :
    100 ≤ 100*a+42*b+32*c+27*d := by
  have hc := hd.trans hcd
  have hb := hc.trans hbc
  have ha := hb.trans hab
  have l : 10000*(a^2+b^2) ≤ (100*a+42*b)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hab hb]
  have m : 10000*(a^2+b^2+c^2) ≤ (100*a+42*b+32*c)^2 := by
    nlinarith only [l,sq_nonneg c,mul_le_mul_of_nonneg_right
      (show 142*c ≤ 100*a+42*b by linarith) hc]
  nlinarith [mul_le_mul_of_nonneg_right
    (show 174*d ≤ 100*a+42*b+32*c by linarith) hd, sq_nonneg d]
theorem early_bound (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (ht : 0 ≤ t) (hu : t ≤ 4/23) :
    graphAt a b c d t ≤ max (2/(Real.sqrt (2-t^2)+t)) (4/3-2*t^2+t^3) ∧
    (graphAt a b c d t = max (2/(Real.sqrt (2-t^2)+t)) (4/3-2*t^2+t^3) → c=0 ∨ a=d) := by
  rcases (hd.trans hcd).eq_or_lt with h|hc
  · have ed : d = 0 := by linarith
    subst c d
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at hn
    have hx : unitNormal ![a,b,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using hn
    have bound := (PairSection.low hab hbc hn ht (by linarith)).2.1
    rw [volumeAt_graph _ _ hx,mag_of_sorted _ hab hbc le_rfl le_rfl] at bound
    exact ⟨le_max_of_le_left bound,fun _ => .inl rfl⟩
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  let s (e : ℝ) := min (t+e) (4/23-e)
  let f (e : ℝ) := graphAt a b c (max d e) (s e)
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
  let S (e : ℝ) := a^2+b^2+c^2+(max d e)^2
  let l (e : ℝ) := a+b+c+max d e
  let j (e : ℝ) := 100*(384*(l e)^2*S e-32*(l e)^4-192*(s e)^2*((l e)^2+4*S e)+
    384*l e*(s e)^3)-S e*(a-max d e)^2 - 800*l e*(S e)^2*48*f e
  have h : 0 ≤ max (g 0) (j 0) := by
    have cg : Continuous (fun e => max (g e) (j e)) := by unfold g j B S l u s; fun_prop
    apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 4/23))] with e he h₁ h₂
    change 0 < e at he
    change e < c at h₁
    change e < 4/23 at h₂
    apply le_max_iff.mpr
    exact early_positive _ _ _ (max d e) (s e) hab hbc (max_le hcd h₁.le)
      (he.trans_le (le_max_right _ _)) (lt_min (by positivity) (sub_pos.mpr h₂))
      (by linarith [weighted a b c d hab hbc hcd hd hn,le_max_left d e,
        show s e ≤ 4/23-e from min_le_right _ _])
  have s0 : s 0 = t := by simp only [s, add_zero, sub_zero, min_eq_left hu]
  simp only [le_max_iff,g,j,B,S,l,u,f,s0,max_eq_left hd,hn] at h
  rcases h with h|h
  · let u := 5*(a+b)+2*(c+d)
    let B := (u+5*t)^2+50*1-2*(5*t)^2
    let r := Real.sqrt (2-t^2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    have pu : 0 < u := by unfold u; positivity
    have sq : r^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
    have bl : 10*u*(r+t) ≤ B := by unfold B; nlinarith [sq_nonneg (u-5*r)]
    suffices graphAt a b c d t < 2/(r+t) from
      ⟨le_max_of_le_left this.le,fun e => ((this.trans_le (le_max_left _ _)).ne e).elim⟩
    by_contra! he
    have hv : 0 < graphAt a b c d t := lt_of_lt_of_le (by positivity) he
    have hm := (div_le_iff₀ (by positivity : 0 < r+t)).mp he
    have neg : 960*u - B*48*graphAt a b c d t ≤ 0 := by
      nlinarith only [mul_le_mul_of_nonneg_right bl hv.le, mul_le_mul_of_nonneg_left hm pu.le]
    exact (not_lt_of_ge h) (sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg neg pu.le).trans_lt
      (by positivity : 0 < 10*c^2)))
  · let L := a+b+c+d
    have lp : 0 < L := by unfold L; positivity
    have gap : 0 ≤ 38400*L*(4/3-2*t^2+t^3-graphAt a b c d t) - (a-d)^2 := by
      change 0 ≤ 100*(384*L^2*1-32*L^4-192*t^2*(L^2+4*1)+384*L*t^3)-
        1*(a-d)^2 - 800*L*1^2*48*graphAt a b c d t at h
      linarith only [h,show 0 ≤ (2-L)^2*(32*L*(L+4)+192*t^2) by positivity]
    have hp : 0 < 38400*L := by positivity
    have le := sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans (sub_nonneg.mp gap)) hp)
    refine ⟨le_max_of_le_right le,fun eq => .inr ?_⟩
    have e := le.antisymm (eq.symm ▸ le_max_right (2/(Real.sqrt (2-t^2)+t)) _)
    rw [e,sub_self,mul_zero] at gap
    nlinarith

#print axioms early_bound
end Cube4Maximum
