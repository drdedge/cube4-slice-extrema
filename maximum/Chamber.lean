import Walls
import Symmetry
namespace Cube4Maximum.Subdivision
open Lean.Grind
set_option maxHeartbeats 4000000
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R] [Field R] in
section
private theorem coord0 (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord1 (a b c d t : R) : row a b c d t 1 = b := rfl
private theorem coord2 (a b c d t : R) : row a b c d t 2 = c := rfl
private theorem coord3 (a b c d t : R) : row a b c d t 3 = d := rfl
private theorem coord4 (a b c d t : R) : row a b c d t 4 = t := rfl
end

-- Nearby coordinates may occur in any order, as required by LocalCap.
theorem nearby_formula (a b c d t r X Y Z W : R)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hl : 4*r < t-(a+b-c-d)) (hu : 4*r < -a+b+c+d-t)
    (x1 : a-r < X) (x2 : X < a+r) (y1 : b-r < Y) (y2 : Y < b+r)
    (z1 : c-r < Z) (z2 : Z < c+r) (w1 : d-r < W) (w2 : W < d+r) :
    total (allSigns.map liftI) (row X Y Z W t) = t * chamber X Y Z W t := by
  have one : ((1:Int):R) = 1 := by grind
  have neg : ((-1:Int):R) = -1 := by grind
  simp only [allSigns,List.map_cons,List.map_nil,total,cuts,term,wall,liftI,
    coord0,coord1,coord2,coord3,coord4,one,neg]
  simp (disch := grind) only [ite_eq_left,ite_eq_right]
  unfold chamber
  grind

private theorem nonpositive_cut (k y : R) (h : y ≤ 0) :
    (if 0 ≤ y then k*y*y*y else 0) = 0 := by
  split <;> grind

theorem closed_formula (a b c d t : R)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hl : a+b-c-d ≤ t) (hu : t ≤ -a+b+c+d) :
    total (allSigns.map liftI) (row a b c d t) = t * chamber a b c d t := by
  have one : ((1:Int):R) = 1 := by grind
  have neg : ((-1:Int):R) = -1 := by grind
  simp only [allSigns,List.map_cons,List.map_nil,total,cuts,term,wall,liftI,
    coord0,coord1,coord2,coord3,coord4,one,neg]
  simp (disch := grind) only [ite_eq_left,nonpositive_cut]
  unfold chamber
  grind

-- A cap on the actual signed sum suffices, even if it is only known
-- for positive coordinates. No order assumption is made on perturbations.
theorem sum_symmetry (a b c d t F : R) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (ht : 100*t = 27)
    (hl : a+b-c-d < t) (hu : t < -a+b+c+d)
    (hf : 120778 ≤ 100000*F) (hn : a^2+b^2+c^2+d^2 = 1)
    (he : total (allSigns.map liftI) (row a b c d t) = t*(48*a*b*c*d*F))
    (cap : ∀ X Y Z W : R, 0 < X → 0 < Y → 0 < Z → 0 < W →
      X^2+Y^2+Z^2+W^2 = 1 →
      total (allSigns.map liftI) (row X Y Z W t) ≤ t*(48*X*Y*Z*W*F)) :
    a = b ∧ b = c := by
  obtain ⟨s,hs,hs1,hs2⟩ := small_step (t-(a+b-c-d)) (-a+b+c+d-t) (by grind) (by grind)
  obtain ⟨r,hr,hr1,hr2⟩ := small_step s d hs hd
  have near := nearby_formula a b c d t r
  have hp : 0 < t := by grind
  rw [near a b c d hab hbc hcd (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)] at he
  apply symmetry a b c d t F hab hbc hcd (by grind) (by grind) hf hn
  · have := congrArg (fun v => 100*v) he
    grind
  refine ⟨r,hr,?_⟩
  intro X Y Z W x1 x2 y1 y2 z1 z2 w1 w2 norm
  have hc := cap X Y Z W (by grind) (by grind) (by grind) (by grind) norm
  rw [near X Y Z W hab hbc hcd (by grind) (by grind) x1 x2 y1 y2 z1 z2 w1 w2] at hc
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos hp (show 0 < chamber X Y Z W t - 48*X*Y*Z*W*F by grind)
  grind

#print axioms sum_symmetry
end Cube4Maximum.Subdivision
