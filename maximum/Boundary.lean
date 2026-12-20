import Integer
namespace Cube4Maximum.Subdivision
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

-- The strict inequality persists in a neighbourhood of a degenerate normal.
theorem zero_gap (x : Point R) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : x 3 = 0) (hn : x ≠ zero) (he : H x x = 0) :
    x 4 < x 0+x 1-x 2-x 3 := by
  have pos : 0 < x 0 := by
    apply Classical.byContradiction
    intro h
    have h0 : x 0 = 0 := by grind
    have h1 : x 1 = 0 := by grind
    have h2 : x 2 = 0 := by grind
    unfold H at he
    rw [h0,h1,h2,hd] at he
    have h4 : x 4 = 0 := by
      by_cases hp : 0 < x 4
      · have := OrderedRing.mul_pos hp hp
        grind
      by_cases hm : x 4 < 0
      · have hp' : 0 < -x 4 := by grind
        have := OrderedRing.mul_pos hp' hp'
        grind
      grind
    apply hn
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => simp only [zero]; grind
  apply Classical.byContradiction
  intro h
  have sq (a : R) (ha : 0 ≤ a) (ha' : a ≤ x 4) : a*a ≤ x 4*x 4 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ x 4-a by grind) (show 0 ≤ x 4+a by grind)
    grind
  have s0 := sq (x 0) (by grind) (by grind)
  have s1 := sq (x 1) (by grind) (by grind)
  have s2 := sq (x 2) (by grind) (by grind)
  have := OrderedRing.mul_pos pos pos
  unfold H at he
  rw [hd] at he
  grind

#print axioms zero_gap
end Cube4Maximum.Subdivision
