import Width
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Cube4Maximum
open Filter Topology

private noncomputable def rampSum (a b t : ℝ) : ℝ :=
  max (a+t+b) 0 - max (a+t-b) 0 - max (-a+t+b) 0 + max (-a+t-b) 0

theorem continuous_graph (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
      (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1,
        width p.1 p.2.1 (-27/100 + p.2.2.2*z + p.2.2.1*y))/(8*p.1)) (a,b,c,d) := by
  let g := fun (p : ℝ × ℝ × ℝ × ℝ) (z y : ℝ) =>
    rampSum p.1 p.2.1 (-27/100 + p.2.2.2*z + p.2.2.1*y)
  have h : Continuous (fun p => ∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, g p z y) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry g rampSum
    fun_prop
  have hA : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hB : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) := by fun_prop
  have hD : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => 8*p.1) := by fun_prop
  refine ContinuousAt.div (f := fun p : ℝ × ℝ × ℝ × ℝ =>
    ∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1,
      width p.1 p.2.1 (-27/100 + p.2.2.2*z + p.2.2.1*y)) ?_ hD.continuousAt
      (show (8:ℝ)*a ≠ 0 from mul_ne_zero (by norm_num) ha.ne')
  apply ((h.continuousAt (x := (a,b,c,d))).div hB.continuousAt (show b ≠ 0 from hb.ne')).congr
  filter_upwards [(hA.continuousAt (x := (a,b,c,d))).eventually (lt_mem_nhds ha),
    (hB.continuousAt (x := (a,b,c,d))).eventually (lt_mem_nhds hb)] with p hp hq
  change 0 < p.1 at hp
  change 0 < p.2.1 at hq
  simp only [Pi.div_apply, width_eq _ _ _ hp hq, g, rampSum, intervalIntegral.integral_div]

#print axioms continuous_graph
end Cube4Maximum
