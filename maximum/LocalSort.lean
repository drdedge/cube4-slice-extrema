import Symmetry

namespace Cube4Maximum
open Lean.Grind
set_option maxHeartbeats 3000000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private def OnSphereCap (a b c d t F : R) : Prop :=
  a^2+b^2+c^2+d^2 = 1 → chamber a b c d t ≤ 48*a*b*c*d*F

-- Each comparator preserves the two intervals centred at ordered coordinates.
private theorem compare_pair (x y a b r : R) (P : R → R → Prop)
    (swap : P y x → P x y) (hab : b ≤ a)
    (hx : a-r < x) (hx' : x < a+r) (hy : b-r < y) (hy' : y < b+r) :
    ∃ u v, v ≤ u ∧ x ≤ u ∧ y ≤ u ∧ v ≤ x ∧ v ≤ y ∧ (∀ f, f ≤ x → f ≤ y → f ≤ v) ∧
      a-r < u ∧ u < a+r ∧ b-r < v ∧ v < b+r ∧ (P u v → P x y) := by
  by_cases h : y ≤ x
  · exact ⟨x,y,h,by grind,h,h,by grind,by grind,hx,hx',hy,hy',id⟩
  exact ⟨y,x,by grind,by grind,by grind,by grind,by grind,
    by grind,by grind,by grind,by grind,by grind,swap⟩

private theorem swap_first (x y z w t F : R) :
    OnSphereCap y x z w t F → OnSphereCap x y z w t F := by
  unfold OnSphereCap chamber
  grind

private theorem swap_middle (x y z w t F : R) :
    OnSphereCap x z y w t F → OnSphereCap x y z w t F := by
  unfold OnSphereCap chamber
  grind

private theorem swap_last (x y z w t F : R) :
    OnSphereCap x y w z t F → OnSphereCap x y z w t F := by
  unfold OnSphereCap chamber
  grind

theorem sorted_cap (a b c d t F : R) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (hl : a+b-c-d < t) (hu : t < -a+b+c+d)
    (cap : ∀ A B C D : R, B ≤ A → C ≤ B → D ≤ C → 0 ≤ D →
      A^2+B^2+C^2+D^2 = 1 → A+B-C-D ≤ t → t ≤ -A+B+C+D →
      chamber A B C D t ≤ 48*A*B*C*D*F) : LocalCap a b c d t F := by
  obtain ⟨s,hs,hsd,hsl⟩ := small_step d (t-(a+b-c-d)) hd (by grind)
  obtain ⟨r,hr,hrs,hru⟩ := small_step s (-a+b+c+d-t) hs (by grind)
  refine ⟨r,hr,?_⟩
  intro x y z w hx hx' hy hy' hz hz' hw hw'
  obtain ⟨x₁,y₁,h₁,_,_,_,_,_,hx₁,hx₁',hy₁,hy₁',p₁⟩ :=
    compare_pair x y a b r (fun u v => OnSphereCap u v z w t F)
      (swap_first x y z w t F) hab hx hx' hy hy'
  apply p₁
  obtain ⟨y₂,z₂,h₂,_,_,h₂₁,_,_,hy₂,hy₂',hz₂,hz₂',p₂⟩ :=
    compare_pair y₁ z b c r (fun u v => OnSphereCap x₁ u v w t F)
      (swap_middle x₁ y₁ z w t F) hbc hy₁ hy₁' hz hz'
  apply p₂
  obtain ⟨z₃,w₃,h₃,_,_,h₃₂,_,_,hz₃,hz₃',hw₃,hw₃',p₃⟩ :=
    compare_pair z₂ w c d r (fun u v => OnSphereCap x₁ y₂ u v t F)
      (swap_last x₁ y₂ z₂ w t F) hcd hz₂ hz₂' hw hw'
  apply p₃
  obtain ⟨x₄,y₄,h₄,_,_,_,_,lo₄,hx₄,hx₄',hy₄,hy₄',p₄⟩ :=
    compare_pair x₁ y₂ a b r (fun u v => OnSphereCap u v z₃ w₃ t F)
      (swap_first x₁ y₂ z₃ w₃ t F) hab hx₁ hx₁' hy₂ hy₂'
  apply p₄
  obtain ⟨y₅,z₅,h₅,_,_,h₅₄,_,lo₅,hy₅,hy₅',hz₅,hz₅',p₅⟩ :=
    compare_pair y₄ z₃ b c r (fun u v => OnSphereCap x₄ u v w₃ t F)
      (swap_middle x₄ y₄ z₃ w₃ t F) hbc hy₄ hy₄' hz₃ hz₃'
  apply p₅
  obtain ⟨x₆,y₆,h₆,_,_,_,_,lo₆,hx₆,hx₆',hy₆,hy₆',p₆⟩ :=
    compare_pair x₄ y₅ a b r (fun u v => OnSphereCap u v z₅ w₃ t F)
      (swap_first x₄ y₅ z₅ w₃ t F) hab hx₄ hx₄' hy₅ hy₅'
  apply p₆
  intro h
  have hw₄ := lo₄ w₃ (by grind) (by grind)
  have hw₅ := lo₅ w₃ hw₄ h₃
  have hz₆ := lo₆ z₅ (by grind) h₅
  exact cap x₆ y₆ z₅ w₃ h₆ hz₆ hw₅ (by grind) h (by grind) (by grind)

#print axioms sorted_cap
end Cube4Maximum
