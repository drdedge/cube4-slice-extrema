import Five
import FiveLoss
import FiveBound
import MinClass

namespace Cube4Maximum
open intervalIntegral
set_option maxHeartbeats 1000000

/-- The two tails contribute triangular areas after clipping at the support. -/
private theorem overshoot (e t h : ℝ) (he : 0 < e) (ht : 0 ≤ t) (hh : t < h) :
    (∫ z in (-1:ℝ)..1, max (|t-e*z|-h) 0) =
      ((max (e+t-h) 0)^2 + (max (e-t-h) 0)^2)/(2*e) := by
  have split (z : ℝ) : max (|t-e*z|-h) 0 =
      ramp 1 (t-h+e*(-z)) + ramp 1 (-t-h+e*z) := by
    simp only [ramp,pow_one]
    rcases le_total 0 (t-e*z) with hz|hz
    · rw [abs_of_nonneg hz,max_eq_right (by linarith : -t-h+e*z ≤ 0),add_zero]
      ring_nf
    · rw [abs_of_nonpos hz,max_eq_right (by linarith : t-h+e*(-z) ≤ 0),zero_add]
      ring_nf
  simp_rw [split]
  have flip := integral_comp_neg (a := (-1:ℝ)) (b := 1) (fun z => ramp 1 (t-h+e*z))
  simp only [neg_neg] at flip
  rw [integral_add, flip, integrate_ramp 1 (by decide) _ _ he, integrate_ramp 1 (by decide) _ _ he]
  · norm_num [ramp,max_eq_right (by linarith : t-h-e ≤ 0),
      max_eq_right (by linarith : -t-h-e ≤ 0),show t-h+e=e+t-h by ring,
      show -t-h+e=e-t-h by ring]
    ring
  all_goals apply Continuous.intervalIntegrable; unfold ramp; fun_prop

private theorem avg_strict (a b c d e t r h L : ℝ)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (ht : 0 ≤ t)
    (hr : 0 < r) (hh : t < h) (hl : h < L)
    (loss : 3*((max (e+t-h) 0)^2+(max (e-t-h) 0)^2)/(4*e*(L-h)) < 1-r)
    (lower : ∀ s, 1 - 3 * max (|s|-h) 0 / (L-h) ≤ r * graphAt a b c d s) :
    1 < section5 a b c d e t := by
  have hc := graphAt_continuous a b c d ha hb
  have hi := integral_mono_on (μ := MeasureTheory.volume) (a := (-1:ℝ)) (b := 1) (by norm_num)
    (f := fun z => 1 - 3 * max (|t-e*z|-h) 0 / (L-h))
    (g := fun z => r * graphAt a b c d (t-e*z))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun z _ => lower _)
  rw [integral_sub (intervalIntegrable_const) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_const, smul_eq_mul, integral_div, integral_const_mul, overshoot e t h he ht hh,
      integral_const_mul] at hi
  rw [show 3 * (((max (e+t-h) 0)^2+(max (e-t-h) 0)^2)/(2*e))/(L-h) =
      2 * (3*((max (e+t-h) 0)^2+(max (e-t-h) 0)^2)/(4*e*(L-h))) by
        have := sub_pos.mpr hl
        field_simp
        ring] at hi
  apply lt_of_mul_lt_mul_left _ hr.le
  unfold section5
  linarith

/-- The axis alone minimises among ordered unit normals, including at zero. -/
theorem section5_minimum (a b c d e t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hde : e ≤ d) (he : 0 ≤ e) (hn : a^2+b^2+c^2+d^2+e^2=1)
    (ht : 0 ≤ t) (hu : t ≤ 1/10) :
    1 ≤ section5 a b c d e t ∧ (section5 a b c d e t = 1 ↔
      a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) := by
  rcases he.eq_or_lt with h|h
  · subst e
    simp only [section5,zero_mul,sub_zero,integral_const,smul_eq_mul]
    rw [show (1 - -1) * graphAt a b c d t / 2 = graphAt a b c d t by ring]
    norm_num at hn
    have ha : 0 < a := by
      by_contra! h
      rw [show a=0 by linarith,show b=0 by linarith,show c=0 by linarith,
        show d=0 by linarith] at hn
      norm_num at hn
    have hx : t < Real.sqrt 2-1 := by
      have h : 11/10 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 11/10)).mpr (by norm_num)
      linarith
    refine ⟨(endpoint_min _ _ _ _ hab hbc hcd hde hn).trans
      (graphAt_mono _ _ _ _ _ _ ha (by linarith) (by linarith) hde hbc hcd ht hx.le), ?_⟩
    simp [ordered_min_iff _ _ _ _ _ hab hbc hcd hde hn ht hx.le, hx.ne]
  have hb := h.trans_le (hde.trans (hcd.trans hbc))
  obtain ⟨hr,hr2,hh,hl,loss⟩ := five_loss a b c d e t hab hbc hcd hde h hn ht hu
  have strict := avg_strict a b c d e t _ _ _ (hb.trans_le hab) hb h ht hr hh hl loss
    (fun s => graph_lower _ _ _ _ _ _ _ s hab hbc hcd (h.trans_le hde) hr
      (by linarith) rfl rfl hl)
  exact ⟨strict.le, iff_of_false strict.ne' (fun p => h.ne' p.2.2.2.2)⟩

/-- Integrate strict section comparisons. At zero width every direction ties. -/
theorem slab5_minimum (a b c d e t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hde : e ≤ d) (he : 0 ≤ e) (hn : a^2+b^2+c^2+d^2+e^2=1)
    (ht : 0 < t) (hu : t ≤ 1/10) :
    t ≤ slab5 a b c d e t ∧ (slab5 a b c d e t = t ↔
      a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) := by
  have one : (∫ _ in (0:ℝ)..t, (1:ℝ)) = t := by simp
  have bound (s : ℝ) := section5_minimum a b c d e s hab hbc hcd hde he hn
  by_cases axis : a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0
  · have eq : slab5 a b c d e t = t := by
      refine Eq.trans (integral_congr ?_) one
      rw [Set.uIcc_of_le ht.le]
      exact fun s hs => (bound s hs.1 (hs.2.trans hu)).2.mpr axis
    exact ⟨eq.ge, iff_of_true eq axis⟩
  have hb : 0 < b := by
    by_contra! h
    have eb : b=0 := by linarith
    have ec : c=0 := by linarith
    have ed : d=0 := by linarith
    have ee : e=0 := by linarith
    rw [eb,ec,ed,ee] at hn
    exact axis ⟨by nlinarith,eb,ec,ed,ee⟩
  have hc := graphAt_continuous a b c d (hb.trans_le hab) hb
  have cont : Continuous (section5 a b c d e) := by
    unfold section5
    apply Continuous.div_const
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  have strict : t < slab5 a b c d e t := by
    refine one.symm.trans_lt (integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      ht continuousOn_const cont.continuousOn (fun s hs => (bound s hs.1.le (hs.2.trans hu)).1) ?_)
    exact ⟨t,⟨ht.le,le_rfl⟩,(bound t ht.le hu).1.lt_of_ne
      (fun h => axis ((bound t ht.le hu).2.mp h.symm))⟩
  exact ⟨strict.le, iff_of_false strict.ne' axis⟩

#print axioms section5_minimum
#print axioms slab5_minimum
end Cube4Maximum
