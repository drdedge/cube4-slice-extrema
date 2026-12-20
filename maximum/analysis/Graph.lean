import Width
import Ramp
import Exclusion

namespace Cube4Maximum
open Subdivision
noncomputable section
set_option maxHeartbeats 4000000

def graphValue (a b c d : ℝ) :=
  (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, ∫ x in (-1:ℝ)..1,
    if |(-27/100 + d*z + c*y) + b*x| ≤ a then (1:ℝ) else 0)/(8*a)

private theorem expandWidth (a b c d z y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    width a b (-27/100 + d*z + c*y) =
    (ramp 1 (a+b-27/100 + d*z + c*y) - ramp 1 (a-b-27/100 + d*z + c*y) -
     ramp 1 (-a+b-27/100 + d*z + c*y) + ramp 1 (-a-b-27/100 + d*z + c*y))/b := by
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

theorem graph_eq (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    graphValue a b c d = signedValue a b c d := by
  change (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, width a b (-27/100 + d*z + c*y))/(8*a) = _
  simp only [expandWidth a b c d _ _ ha hb]
  simp (disch := apply Continuous.intervalIntegrable; unfold ramp; fun_prop) only
    [intervalIntegral.integral_div,intervalIntegral.integral_sub,intervalIntegral.integral_add,
     integrate_ramp 1 (by decide) c _ hc]
  have eq (t : ℝ) (z : ℝ) : t + d*z + c = t + c + d*z := by ring
  have eq' (t : ℝ) (z : ℝ) : t + d*z - c = t - c + d*z := by ring
  simp only [eq,eq']
  simp only [integrate_ramp 2 (by decide) d _ hd]
  unfold signedValue
  simp only [allSigns,List.map_cons,List.map_nil,total,cutRamp,wall,liftI,
    coord0,coord1,coord2,coord3,coord4]
  norm_num
  ring_nf

#print axioms graph_eq
end
end Cube4Maximum
