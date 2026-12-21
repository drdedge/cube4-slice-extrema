import SlabInt

namespace Cube4Maximum
open intervalIntegral
set_option maxHeartbeats 1800000

/-- The two translated intervals and the central interval have disjoint interiors.
The clipped antiderivative also deals with touching endpoints. -/
private theorem tail_width (a b t u z : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hs : u ≤ t-a) :
    width a b (-t+z) + width a b (- -t+z) + width u b z ≤ 2 := by
  let F (x : ℝ) := max (x+b) 0 - max (x-b) 0
  have bound (x : ℝ) : 0 ≤ F x ∧ F x ≤ 2*b := by unfold F; grind
  have mono : Monotone F := by intro x y h; unfold F; grind
  have e (v w : ℝ) (hv : 0 < v) : width v b w = (F (v+w)-F (-v+w))/b := by
    rw [width_eq v b w hv hb]
    unfold F
    ring
  rw [e a _ ha,e a _ ha,e u _ hu,← add_div,← add_div,div_le_iff₀ hb]
  linarith only [(bound (-a+(-t+z))).1,(bound (a+(- -t+z))).2,
    mono (show a+(-t+z) ≤ -u+z by linarith),
    mono (show u+z ≤ -a+(- -t+z) by linarith)]

private theorem tail_permute (a b c z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    c * (∫ x in (-1:ℝ)..1, width a b (z+c*x)) =
      a * (∫ x in (-1:ℝ)..1, width c a (z+b*x)) := by
  have hw (p q v x : ℝ) (hp : 0 < p) (hq : 0 < q) : width p q (z+v*x) =
      (ramp 1 (p+z+q+v*x) - ramp 1 (p+z-q+v*x) -
       ramp 1 (-p+z+q+v*x) + ramp 1 (-p+z-q+v*x))/q := by
    rw [width_eq _ _ _ hp hq]
    simp only [ramp,pow_one]
    ring_nf
  simp only [hw a b c _ ha hb,hw c a b _ hc ha]
  simp (disch := apply Continuous.intervalIntegrable; unfold ramp; fun_prop) only
    [integral_div,integral_sub,integral_add,integrate_ramp 1 (by decide) c _ hc,
      integrate_ramp 1 (by decide) b _ hb]
  norm_num
  field_simp
  ring_nf

private theorem tail_change (b c z r q : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hq : 0 < q) :
    (∫ s in -q..q, width (b/r) (c/r) (-s+z/r)) =
      (b/r) * (∫ y in (-1:ℝ)..1, width (r*q) b (z+c*y)) := by
  rw [integral_comp_neg (fun s => width (b/r) (c/r) (s+z/r)),neg_neg]
  have e := integral_comp_mul_left (a := (-1:ℝ)) (b := 1)
    (fun s => width (b/r) (c/r) (s+z/r)) hq.ne'
  simp only [mul_neg,mul_one,smul_eq_mul] at e
  have w (x : ℝ) : width (b/r) (c/r) (q*x+z/r) = width b c (z+r*q*x) := by
    unfold width
    congr 1
    funext y
    simp only [show q*x+z/r+c/r*y = (z+r*q*x+c*y)/r by field_simp; ring,
      abs_div,abs_of_pos hr,div_le_div_iff_of_pos_right hr]
  simp only [w] at e
  have p := tail_permute b c (r*q) z hb hc (mul_pos hr hq)
  rw [e] at p
  field_simp at p ⊢
  linarith only [p]

private theorem tail_average (f g h : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g)
    (ch : Continuous h) (K : ℝ) (bound : ∀ x, f x + g x + h x ≤ K) :
    (∫ x in (-1:ℝ)..1, f x) + (∫ x in (-1:ℝ)..1, g x) + (∫ x in (-1:ℝ)..1, h x) ≤ 2*K := by
  have fg : Continuous (fun x => f x + g x) := cf.add cg
  have fgh : Continuous (fun x => f x + g x + h x) := fg.add ch
  have e := integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1:ℝ) ≤ 1)
    (fgh.intervalIntegrable _ _) (intervalIntegrable_const (c := K))
    (fun x _ => bound x)
  rw [integral_add (fg.intervalIntegrable _ _) (ch.intervalIntegrable _ _),
    integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),integral_const,
    smul_eq_mul] at e
  linarith only [e]

theorem tail_integral (a b c d t r q : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (_hd : 0 ≤ d) (hr : 0 < r) (hq : 0 < q) (hs : r*q ≤ t-a) :
    2*a*graphAt a b c d t + (∫ s in (0:ℝ)..q, graphAt (b/r) (c/r) (d/r) 0 s) ≤ 1 := by
  let I (v w : ℝ) := ∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, width v b (-w+d*z+c*y)
  have C (v w : ℝ) (hv : 0 < v) :
      Continuous (fun z : ℝ => ∫ y in (-1:ℝ)..1, width v b (-w+d*z+c*y)) := by
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    simp_rw [width_eq _ _ _ hv hb]
    fun_prop
  have bound : I a t + I a (-t) + I (r*q) 0 ≤ 2*(2*2) := by
    apply tail_average _ _ _ (C a t ha) (C a (-t) ha) (C (r*q) 0 (mul_pos hr hq))
    intro z
    apply tail_average
    · simp_rw [width_eq _ _ _ ha hb]; fun_prop
    · simp_rw [width_eq _ _ _ ha hb]; fun_prop
    · simp_rw [width_eq _ _ _ (mul_pos hr hq) hb]; fun_prop
    intro y
    simpa only [neg_zero,zero_add,add_assoc (-t),add_assoc (- -t)] using
      tail_width a b t (r*q) (d*z+c*y) ha hb (mul_pos hr hq) hs
  have rep (w : ℝ) : I a w = 8*a*graphAt a b c d w := by
    unfold I graphAt
    field_simp
  rw [rep,rep,graphAt_neg] at bound
  have central : (∫ s in (0:ℝ)..q, graphAt (b/r) (c/r) (d/r) 0 s) = I (r*q) 0 / 8 := by
    rw [graphAt_integral _ _ _ _ _ (div_pos hb hr) (div_pos hc hr)]
    unfold I
    simp only [zero_mul,add_zero,neg_zero,zero_add,show ∀ y : ℝ, d/r*y = d*y/r from fun y => by ring,
      tail_change b c _ r q hb hc hr hq,
      integral_const_mul,integral_const,smul_eq_mul]
    field_simp
    ring
  rw [central]
  linarith only [bound]

#print axioms tail_integral
end Cube4Maximum
