import Offset
namespace Cube4Maximum
open Subdivision
noncomputable section
set_option maxHeartbeats 4000000

private theorem expandWidth (a b c d p z y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    width a b (-p + d*z + c*y) =
    (ramp 1 (a+b-p + d*z + c*y) - ramp 1 (a-b-p + d*z + c*y) -
     ramp 1 (-a+b-p + d*z + c*y) + ramp 1 (-a-b-p + d*z + c*y))/b := by
  rw [width_eq _ _ _ ha hb]
  simp only [ramp,pow_one]
  ring_nf

private theorem cutRamp (s x : Point ℝ) :
    cuts s x = s 0*s 1*s 2*s 3*x 4*ramp 3 (wall s x) := by
  unfold cuts term ramp
  split
  · rename_i h
    rw [max_eq_left h]
    ring
  · rename_i h
    simp [max_eq_right (le_of_not_ge h)]

private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord1 {R : Type} (a b c d t : R) : row a b c d t 1 = b := rfl
private theorem coord2 {R : Type} (a b c d t : R) : row a b c d t 2 = c := rfl
private theorem coord3 {R : Type} (a b c d t : R) : row a b c d t 3 = d := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

theorem graph_total (a b c d p : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    total (allSigns.map liftI) (row a b c d p) = p*(48*a*b*c*d*graphAt a b c d p) := by
  change _ = p*(48*a*b*c*d*((∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, width a b (-p + d*z + c*y))/(8*a)))
  simp only [expandWidth a b c d p _ _ ha hb]
  simp (disch := apply Continuous.intervalIntegrable; unfold ramp; fun_prop) only
    [intervalIntegral.integral_div,intervalIntegral.integral_sub,intervalIntegral.integral_add,
     integrate_ramp 1 (by decide) c _ hc]
  have eq (t : ℝ) (z : ℝ) : t + d*z + c = t + c + d*z := by ring
  have eq' (t : ℝ) (z : ℝ) : t + d*z - c = t - c + d*z := by ring
  simp only [eq,eq']
  simp only [integrate_ramp 2 (by decide) d _ hd]
  simp only [allSigns,List.map_cons,List.map_nil,total,cutRamp,wall,liftI,
    coord0,coord1,coord2,coord3,coord4]
  norm_num
  field_simp
  ring_nf

theorem graph_chamber (a b c d p : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (hp : 0 < p) (hl : a+b-c-d ≤ p)
    (hu : p ≤ -a+b+c+d) :
    chamber a b c d p = 48*a*b*c*d*graphAt a b c d p := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  exact mul_left_cancel₀ hp.ne' ((closed_formula a b c d p hab hbc hcd hd.le hl hu).symm.trans
    (graph_total a b c d p (hb.trans_le hab) hb hc hd))

#print axioms graph_total
end
end Cube4Maximum
