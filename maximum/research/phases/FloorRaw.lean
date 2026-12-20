import SlabFormula
import DeepSlab
namespace Cube4Maximum.Floor
open Subdivision MeasureTheory intervalIntegral Filter Topology
set_option maxHeartbeats 2000000
private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord1 {R : Type} (a b c d t : R) : row a b c d t 1 = b := rfl
private theorem coord2 {R : Type} (a b c d t : R) : row a b c d t 2 = c := rfl
private theorem coord3 {R : Type} (a b c d t : R) : row a b c d t 3 = d := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

noncomputable def slab (a b c d t : ℝ) := ∫ z in (0:ℝ)..t, graphAt a b c d z

theorem raw (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hd : 0 < d)
    (ht : a+b ≤ t) (h : t < a+b+c+d) :
    192*a*b*c*d*(1-slab a b c d t) = (a+b+c+d-t)^4 - ramp 4 (a+b+c-d-t) := by
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  rw [slab, ← slab_total a b c d t ha hb hc hd]
  simp only [allSigns,List.map_cons,List.map_nil,slabNum,wall,liftI,
    coord0,coord1,coord2,coord3,coord4]
  norm_num
  unfold ramp
  have neg (x : ℝ) (hx : x ≤ 0) : max x 0 = 0 := max_eq_right hx
  rw [max_eq_left (sub_nonneg.mpr h.le)]
  rw [neg (a + b + -c + d - t) (by linarith),
      neg (a + b + -c + -d - t) (by linarith),
      neg (a + -b + c + d - t) (by linarith),
      neg (a + -b + c + -d - t) (by linarith),
      neg (a + -b + -c + d - t) (by linarith),
      neg (a + -b + -c + -d - t) (by linarith),
      neg (-a + b + c + d - t) (by linarith),
      neg (-a + b + c + -d - t) (by linarith),
      neg (-a + b + -c + d - t) (by linarith),
      neg (-a + b + -c + -d - t) (by linarith),
      neg (-a + -b + c + d - t) (by linarith),
      neg (-a + -b + c + -d - t) (by linarith),
      neg (-a + -b + -c + d - t) (by linarith),
      neg (-a + -b + -c + -d - t) (by linarith)]
  simp only [zero_pow (by decide : 4 ≠ 0), neg_zero, add_zero, sub_eq_add_neg]

private theorem two (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hd : 0 ≤ d)
    (ht : a+b ≤ t) (h : d < a+b+c-t) :
    24*a*b*c*(1-slab a b c d t) = (a+b+c-t)^3+(a+b+c-t)*d^2 := by
  have hc : 0 < c := by linarith
  have hb := hc.trans_le bc
  have cf : Continuous (fun e => slab a b c e t) := by
    unfold slab
    apply continuous_parametric_intervalIntegral_of_continuous _ (by fun_prop)
    unfold Function.uncurry graphAt
    apply Continuous.div_const
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    simp_rw [width_eq _ _ _ (hb.trans_le ab) hb]
    fun_prop
  have step (e : ℝ) (he : 0 < e) (ec : e ≤ c) (eu : e < a+b+c-t) :
      24*a*b*c*(1-slab a b c e t) = (a+b+c-t)^3+(a+b+c-t)*e^2 := by
    have H := raw a b c e t ab bc ec he ht (by linarith)
    rw [ramp,max_eq_left (by linarith)] at H
    apply mul_left_cancel₀ he.ne'
    linarith only [H]
  rcases hd.eq_or_lt with rfl|p
  · let g := fun e => 24*a*b*c*(1-slab a b c e t) - ((a+b+c-t)^3+(a+b+c-t)*e^2)
    have cg : Continuous g := by unfold g; fun_prop
    have E : g 0 = 0 := by
      apply tendsto_nhds_unique (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with e he hec heu
      exact (sub_eq_zero.mpr (step e he (le_of_lt hec) heu)).symm
    exact sub_eq_zero.mp E
  · exact step d p cd h

theorem two_strict (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hd : 0 ≤ d)
    (n : a^2+b^2+c^2+d^2=1) (ht : 5/3 ≤ t) (h : d < a+b+c-t) :
    1-(2-t)^4/12 < slab a b c d t := by
  have U : a+b ≤ 17/12 := by nlinarith [sq_nonneg (a-b)]
  have V : a+b+c ≤ 26/15 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have P : 1/4 ≤ c := by linarith
  have Q : 11/20 ≤ a := by linarith
  have F := two a b c d t ab bc cd hd (by linarith) h
  have L : 11/320 ≤ a*b*c := by
    have B : 11/20 * (1/4) ≤ a*b := mul_le_mul Q (P.trans bc) (by norm_num) (by linarith)
    nlinarith only [mul_le_mul B P (by norm_num) (by linarith)]
  let u := a+b+c-t
  have hu : 0 < u := hd.trans_lt h
  have up : u ≤ (2-t)/5 := by unfold u; linarith
  have cube := pow_le_pow_left₀ hu.le up 3
  have gap : (1:ℝ)/125 < a*b*c*(2-t) := by
    nlinarith only [mul_le_mul L (show 4/15 ≤ 2-t by linarith) (by norm_num) (by linarith)]
  have tail : u^3 < a*b*c*(2-t)^4 := by
    linarith only [cube,mul_lt_mul_of_pos_right gap (show 0 < (2-t)^3 by
      have : 0 < 2-t := by linarith
      positivity)]
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ a*b*c)
  change d < u at h
  change 24*a*b*c*(1-slab a b c d t) = u^3+u*d^2 at F
  linarith only [F,tail,mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (n := 2) h hd (by decide)) hu]

end Cube4Maximum.Floor
