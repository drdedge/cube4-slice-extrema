import Maximum
namespace Cube4Maximum
open Lean.Grind
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

-- Reflect in a plane with normal (u,1,-1-u), then swap coordinates 2 and 3.
-- The reflection parameter w satisfies (1+u+u²)w = b-c+u(a-c).
theorem perturb (a b c u : R) (hab : b < a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (ha : a ≤ 1) (hu : 0 < u) (hs : 8*u < a-b) :
    ∃ X Y Z : R, X+Y+Z = a+b+c ∧ X^2+Y^2+Z^2 = a^2+b^2+c^2 ∧
      a-4*u < X ∧ X < a ∧ b-4*u < Y ∧ Y < b+4*u ∧
      c-4*u < Z ∧ Z < c+4*u ∧ X*Y*Z < a*b*c := by
  let D := 1+u+u^2
  let N := b-c+u*(a-c)
  let w := D⁻¹*N
  have ht := OrderedRing.mul_pos hu hu
  have hd : 0 < D := by unfold D; grind
  have hu' := OrderedRing.mul_pos hu (show 0 < a-c by grind)
  have hw : 0 < w := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hd)
    (show 0 < N by unfold N; grind)
  have he : D*w = N := by
    have hi := Field.inv_mul_cancel (show D ≠ 0 by grind)
    have := congrArg (fun x : R => x*N) hi
    unfold w
    grind
  have hu1 := OrderedRing.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ 1-a+c by grind)
  have hw1 : w < 1 := by
    apply Classical.byContradiction
    intro hn
    have hz := OrderedRing.mul_nonneg (show 0 ≤ D by grind) (show 0 ≤ w-1 by grind)
    unfold D N at he
    unfold D at hz
    grind
  have hv := OrderedRing.mul_pos hu hw
  have hq := OrderedRing.mul_pos hu (show 0 < 1-w by grind)
  have hl := OrderedRing.mul_pos hu hv
  have hr := OrderedRing.mul_pos hu (show 0 < 1-u*w by grind)
  have eq : w+u*w+u^2*w = b-c+u*(a-c) := by
    unfold D N at he
    grind
  let X := a-u*w
  let Y := c+(1+u)*w
  let Z := b-w
  have hsum : X+Y+Z = a+b+c := by unfold X Y Z; grind
  have hsq : X^2+Y^2+Z^2 = a^2+b^2+c^2 := by
    have := congrArg (fun x : R => x*w) eq
    unfold X Y Z
    grind
  refine ⟨X,Y,Z,hsum,hsq,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold X; grind
  · unfold X; grind
  · unfold Y; grind
  · unfold Y; grind
  · unfold Z; grind
  · unfold Z; grind
  exact product_drop a b c X Y Z hsum hsq (by unfold X; grind) (by unfold X; grind) hbc


-- Radius is measured in the maximum norm on the sphere.
def LocalCap (a b c d t F : R) : Prop :=
  ∃ r : R, 0 < r ∧ ∀ X Y Z W : R,
    a-r < X → X < a+r → b-r < Y → Y < b+r →
    c-r < Z → Z < c+r → d-r < W → W < d+r →
    X^2+Y^2+Z^2+W^2 = 1 →
    chamber X Y Z W t ≤ 48*X*Y*Z*W*F

theorem small_step (r g : R) (hr : 0 < r) (hg : 0 < g) :
    ∃ u : R, 0 < u ∧ 4*u < r ∧ 8*u < g := by
  have h : (0:R) < 16 := by grind
  have hi := Field.IsOrdered.inv_pos_iff.mpr h
  have he := Field.inv_mul_cancel (show (16:R) ≠ 0 by grind)
  by_cases hrg : r ≤ g
  · have ht := congrArg (fun x : R => x*r) he
    exact ⟨(16:R)⁻¹*r,OrderedRing.mul_pos hi hr,by grind,by grind⟩
  · have ht := congrArg (fun x : R => x*g) he
    exact ⟨(16:R)⁻¹*g,OrderedRing.mul_pos hi hg,by grind,by grind⟩

theorem top_tie (a b c d t F : R) (ha : a ≤ 1) (hab : b ≤ a) (hbc : c ≤ b)
    (hc : 0 ≤ c) (hd : 83 < 200*d) (hf : 120778 ≤ 100000*F)
    (hn : a^2+b^2+c^2+d^2 = 1) (he : chamber a b c d t = 48*a*b*c*d*F)
    (cap : LocalCap a b c d t F) : a = b := by
  apply Classical.byContradiction
  intro h
  obtain ⟨r,hr,cap⟩ := cap
  have hgap : b < a := by grind
  obtain ⟨u,hu,hu1,hu2⟩ := small_step r (a-b) hr (by grind)
  obtain ⟨X,Y,Z,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := perturb a b c u hgap hbc hc ha hu hu2
  have hbound := cap X Y Z d (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [fixed_triple,h1,h2] at hbound
  rw [fixed_triple] at he
  have hpos := OrderedRing.mul_pos (show 0 < 200*d-83 by grind) (show 0 < F by grind)
  have hz := OrderedRing.mul_pos (show 0 < a*b*c-X*Y*Z by grind)
    (show 0 < 48*d*F-24 by grind)
  grind


theorem symmetry (a b c d t F : R) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hw : 100*(a+b-c-d) ≤ 27)
    (hf : 120778 ≤ 100000*F) (hn : a^2+b^2+c^2+d^2 = 1)
    (he : chamber a b c d t = 48*a*b*c*d*F)
    (cap : LocalCap a b c d t F) : a = b ∧ b = c := by
  have hc := third_coordinate a b c d hab hbc hcd hd hn hw
  have ha : a ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have h1 := OrderedRing.mul_pos (show 0 < a-1 by grind) (show 0 < a+1 by grind)
    have h2 := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ b by grind)
    have h3 := OrderedRing.mul_nonneg (show 0 ≤ c by grind) (show 0 ≤ c by grind)
    have h4 := OrderedRing.mul_nonneg hd hd
    grind
  obtain ⟨r,hr,cap⟩ := cap
  constructor
  · refine top_tie a b d c t F ha hab (by grind) hd hc hf (by grind) ?_ ?_
    · unfold chamber at he ⊢
      grind
    refine ⟨r,hr,?_⟩
    intro X Y W Z h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hb := cap X Y Z W h1 h2 h3 h4 h7 h8 h5 h6 (by grind)
    unfold chamber at hb ⊢
    grind
  · refine top_tie b c d a t F (by grind) hbc hcd hd (by grind) hf (by grind) ?_ ?_
    · unfold chamber at he ⊢
      grind
    refine ⟨r,hr,?_⟩
    intro Y Z W X h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hb := cap X Y Z W h7 h8 h1 h2 h3 h4 h5 h6 (by grind)
    unfold chamber at hb ⊢
    grind

#print axioms perturb
#print axioms symmetry
end Cube4Maximum
