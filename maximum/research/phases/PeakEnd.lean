import PeakPartition
import LowMax

namespace Cube4Maximum
open Subdivision Filter Topology intervalIntegral MeasureTheory
set_option maxHeartbeats 1300000

private theorem peak_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (ht : 0 < t) (hl : a^2+b^2+c^2+d^2 ≤ 13*t^2)
    (hu : t^2 ≤ a^2+b^2+c^2+d^2) :
    let S := a^2+b^2+c^2+d^2
    let u := 3*(a+b)+(c+d)
    let B := (u+3*t)^2+18*(S-t^2)
    0 ≤ 1000*(576*u - B*48*graphAt a b c d t)*u^3 - c^2*(13*t^2-S) := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  simp only [sq] at hl hu
  have bound := peakPartition (row a b c d t) hab hbc hcd hd.le ht.le ne
    (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  rw [graph_total _ _ _ _ _ ha hb hc hd] at bound
  let u := 3*(a+b)+(c+d)
  let S := a*a+b*b+c*c+d*d
  change 0 ≤ 1000*(576*u*(a*b*c*d)*t - ((u+3*t)^2+18*(S-t*t))*
    (t*(48*a*b*c*d*graphAt a b c d t)))*(u*u*u) - (a*b*c*d)*(c*c)*(13*(t*t)-S)*t at bound
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d*t)
  convert bound using 1
  unfold u S
  ring

private theorem peak_bound (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (ht : 0 < t) (hl : 1 < 13*t^2) (hu : t ≤ 1) :
    graphAt a b c d t ≤ 2/(Real.sqrt (2-t^2)+t) ∧
    (graphAt a b c d t = 2/(Real.sqrt (2-t^2)+t) → c=0) := by
  rcases (hd.trans hcd).eq_or_lt with h|hc
  · have ed : d = 0 := by linarith
    subst c d
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at hn
    have hx : unitNormal ![a,b,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using hn
    have bound := (PairSection.low hab hbc hn ht.le hu).2.1
    rw [volumeAt_graph _ _ hx,mag_of_sorted _ hab hbc le_rfl le_rfl] at bound
    exact ⟨bound,fun _ => rfl⟩
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  let S (e : ℝ) := a^2+b^2+c^2+(max d e)^2
  let f (e : ℝ) := graphAt a b c (max d e) t
  have cf : Continuous f := by
    unfold f graphAt
    apply Continuous.div_const
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    simp_rw [width_eq _ _ _ (hb.trans_le hab) hb]
    fun_prop
  let u (e : ℝ) := 3*(a+b)+(c+max d e)
  let B (e : ℝ) := (u e+3*t)^2+18*(S e-t^2)
  let g (e : ℝ) := 1000*(576*u e - B e*48*f e)*(u e)^3 - c^2*(13*t^2-S e)
  have h : 0 ≤ g 0 := by
    have cg : Continuous g := by unfold g B S u; fun_prop
    have cs : Continuous S := by unfold S; fun_prop
    have sl : S 0 < 13*t^2 := by simpa only [S,max_eq_left hd,hn] using hl
    apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
      mem_nhdsWithin_of_mem_nhds (cs.continuousAt.eventually (gt_mem_nhds sl))]
      with e he hec hs
    change 0 < e at he
    change e < c at hec
    change S e < 13*t^2 at hs
    exact peak_positive a b c (max d e) t hab hbc (max_le hcd hec.le)
      (he.trans_le (le_max_right _ _)) ht hs.le
      (by nlinarith [le_max_left d e])
  simp only [g,B,S,u,f,max_eq_left hd,hn] at h
  let v := 3*(a+b)+(c+d)
  let D := (v+3*t)^2+18*(1-t^2)
  let r := Real.sqrt (2-t^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have pu : 0 < v := by unfold v; positivity
  have sq : r^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
  have bl : 6*v*(r+t) ≤ D := by unfold D; nlinarith [sq_nonneg (v-3*r)]
  suffices graphAt a b c d t < 2/(r+t) from ⟨this.le,fun e => (this.ne e).elim⟩
  by_contra! he
  have hv : 0 < graphAt a b c d t := lt_of_lt_of_le (by positivity) he
  have hm := (div_le_iff₀ (by positivity : 0 < r+t)).mp he
  have neg : 576*v - D*48*graphAt a b c d t ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_right bl hv.le, mul_le_mul_of_nonneg_left hm pu.le]
  exact (not_lt_of_ge h) (sub_neg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 1000)
      neg) (pow_nonneg pu.le 3)).trans_lt (mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hl))))

/-- The moving pair is uniquely optimal after the tie at 1/√13 through the face at 1. -/
theorem hausdorff_peak_max (t : ℝ) (hl : 1/Real.sqrt 13 < t) (hu : t ≤ 1) :
    let r := Real.sqrt (2-t^2)
    let y : Vector4 := ![(r+t)/2,(r-t)/2,0,0]
    let M := ENNReal.ofReal (2/(r+t))
    unitNormal y ∧ μHE[3] (cubeSection y t) = M ∧
      ∀ x : Vector4, unitNormal x →
        μHE[3] (cubeSection x t) ≤ M ∧ (μHE[3] (cubeSection x t) = M ↔ orbit x y) := by
  have ht : 0 < t := lt_trans (by positivity) hl
  have h := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 13)).mp hl
  have hs : 1 < 13*t^2 := by
    have e := pow_lt_pow_left₀ h zero_le_one (by decide : 2 ≠ 0)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)] at e
    linarith
  exact hausdorff_pair_max_of_bound t ht.le hu
    (fun a b c d ab bc cd hd hn => peak_bound a b c d t ab bc cd hd hn ht hs hu)

#print axioms hausdorff_peak_max
end Cube4Maximum
