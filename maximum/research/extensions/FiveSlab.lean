import FiveFormula

namespace Cube4Maximum
open intervalIntegral

-- Translation commutes with integration, so one primitive suffices for all 32 terms.
private def Primitive5 (f g : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ u v, (∫ x in u..v, f x) = (g v - g u) / 5

private theorem Primitive5.diff {f g : ℝ → ℝ} (h : Primitive5 f g) (a : ℝ) :
    Primitive5 (diffRamp a f) (diffRamp a g) := by
  obtain ⟨hc, hp⟩ := h
  unfold Primitive5 diffRamp
  refine ⟨by fun_prop, fun u v => ?_⟩
  rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_comp_add_right,
    integral_comp_sub_right, hp, hp]
  ring

private theorem primitive_ramp : Primitive5 (ramp 4) (ramp 5) := by
  have aux (u v : ℝ) (h : u < v) :
      (∫ x in u..v, ramp 4 x) = (ramp 5 v - ramp 5 u) / 5 := by
    have hp : 0 < (v-u)/2 := by linarith
    have hi := integrate_ramp 4 (by decide) ((v-u)/2) ((u+v)/2) hp
    rw [integral_comp_add_mul _ hp.ne', smul_eq_mul,
      show (u+v)/2 + (v-u)/2 * (-1) = u by ring,
      show (u+v)/2 + (v-u)/2 * 1 = v by ring,
      show (u+v)/2 + (v-u)/2 = v by ring,
      show (u+v)/2 - (v-u)/2 = u by ring] at hi
    norm_num at hi
    field_simp at hi ⊢
    linarith
  refine ⟨by unfold ramp; fun_prop, fun u v => ?_⟩
  rcases lt_trichotomy u v with h | rfl | h
  · exact aux u v h
  · simp
  · rw [integral_symm, aux v u h]
    ring

-- Each central difference reverses the sign in a reflection identity.
private theorem reflect_diff {f p : ℝ → ℝ} {k : ℝ}
    (h : ∀ x, f x - k*f (-x) = p x) (a : ℝ) (x : ℝ) :
    diffRamp a f x - (-k)*diffRamp a f (-x) = diffRamp a p x := by
  unfold diffRamp
  rw [← h, ← h, neg_add, neg_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  ring_nf

-- At the origin, reflection pairs the positive parts into ordinary fifth
-- powers. Five central differences then leave just a constant.
private theorem signed5_zero (a b c d e : ℝ) :
    signed5 a b c d e 5 0 = 1920*a*b*c*d*e := by
  have h (x : ℝ) : ramp 5 x - 1*ramp 5 (-x) = (fun y : ℝ => y^5) x := by
    unfold ramp
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
      ring
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
      ring
  have H := reflect_diff (reflect_diff (reflect_diff (reflect_diff (reflect_diff h e) d) c) b) a 0
  have he : diffRamp e (fun y : ℝ => y^5) = fun y => 10*e*y^4 + 20*e^3*y^2 + 2*e^5 := by
    funext y; unfold diffRamp; ring
  have hd : diffRamp d (fun y => 10*e*y^4 + 20*e^3*y^2 + 2*e^5) =
      fun y => 80*d*e*y^3 + 80*d*e*(d^2+e^2)*y := by
    funext y; unfold diffRamp; ring
  rw [he,hd,neg_zero] at H
  unfold signed5
  have hc : diffRamp a (diffRamp b (diffRamp c
      (fun y => 80*d*e*y^3 + 80*d*e*(d^2+e^2)*y))) 0 = 3840*a*b*c*d*e := by
    unfold diffRamp
    ring
  rw [hc] at H
  linarith only [H]

/-- Five-coordinate inclusion–exclusion for the integrated section. -/
theorem slab5_formula (a b c d e t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    slab5 a b c d e t = 1 - signed5 a b c d e 5 (-t) / (1920*a*b*c*d*e) := by
  have h : Primitive5 (signed5 a b c d e 4) (signed5 a b c d e 5) :=
    ((((primitive_ramp.diff e).diff d).diff c).diff b).diff a
  unfold slab5
  simp only [section5_formula a b c d e _ ha hb hc hd he]
  rw [integral_div, integral_comp_neg, neg_zero, h.2, signed5_zero]
  field_simp
  ring

#print axioms slab5_formula
end Cube4Maximum
