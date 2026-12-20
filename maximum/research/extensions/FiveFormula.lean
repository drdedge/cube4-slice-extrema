import Five

namespace Cube4Maximum
noncomputable section

/-- A centred finite difference. Each additional coordinate contributes
one more difference and raises the positive-part exponent by one. -/
def diffRamp (a : ℝ) (f : ℝ → ℝ) (u : ℝ) := f (u+a) - f (u-a)

def signed5 (a b c d e : ℝ) (n : ℕ) (u : ℝ) :=
  diffRamp a (diffRamp b (diffRamp c (diffRamp d (diffRamp e (ramp n))))) u

private theorem integrate_diff (a h t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z in (-1:ℝ)..1, diffRamp a f (t+h*z)) =
      (∫ z in (-1:ℝ)..1, f (t+a+h*z)) - (∫ z in (-1:ℝ)..1, f (t-a+h*z)) := by
  unfold diffRamp
  simp only [show ∀ z : ℝ, t+h*z+a = t+a+h*z by intro; ring,
             show ∀ z : ℝ, t+h*z-a = t-a+h*z by intro; ring]
  apply intervalIntegral.integral_sub <;> apply Continuous.intervalIntegrable <;> fun_prop

private theorem width_diff (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    width a b t = diffRamp a (diffRamp b (ramp 1)) t / b := by
  rw [width_eq a b t ha hb]
  simp only [diffRamp,ramp,pow_one]
  ring_nf

private structure Step (h k : ℝ) (f g : ℝ → ℝ) : Prop where
  cont : Continuous f
  eval (t : ℝ) : (∫ z in (-1:ℝ)..1, f (t+h*z)) = g t / k

private theorem Step.diff {h k : ℝ} {f g : ℝ → ℝ} (S : Step h k f g) (a : ℝ) :
    Step h k (diffRamp a f) (diffRamp a g) := by
  have := S.cont
  exact ⟨by unfold diffRamp; fun_prop, fun t => by
    rw [integrate_diff a h t f S.cont, S.eval, S.eval, ← sub_div]; rfl⟩

private theorem stepRamp (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : 0 < b) :
    Step b (b*(n+1:ℝ)) (ramp n) (diffRamp b (ramp (n+1))) :=
  ⟨by unfold ramp; fun_prop, fun t => integrate_ramp n hn b t hb⟩

private theorem graph_diff (a b c d t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    graphAt a b c d t =
      diffRamp a (diffRamp b (diffRamp c (diffRamp d (ramp 3)))) (-t)/(48*a*b*c*d) := by
  have C := ((stepRamp 1 (by decide) c hc).diff b).diff a
  have D := (((stepRamp 2 (by decide) d hd).diff c).diff b).diff a
  simp only [graphAt, width_diff a b _ ha hb, intervalIntegral.integral_div, C.eval]
  simp only [D.eval]
  norm_num
  field_simp
  ring

theorem section5_formula (a b c d e t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    section5 a b c d e t = signed5 a b c d e 4 (-t) / (384*a*b*c*d*e) := by
  have E := ((((stepRamp 3 (by decide) e he).diff d).diff c).diff b).diff a
  simp only [section5, graph_diff a b c d _ ha hb hc hd, intervalIntegral.integral_div,
    show ∀ z : ℝ, -(t-e*z) = -t+e*z by intro; ring, E.eval, signed5]
  norm_num
  field_simp
  ring

#print axioms section5_formula
end
end Cube4Maximum
