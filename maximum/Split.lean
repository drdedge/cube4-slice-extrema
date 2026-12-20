import Integer
namespace Cube4Maximum.Subdivision
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem shrink (v : Point R) (g : R) (hg : 0 < g) (vs : List (Point R))
    (x : Point R) (hx : InCone (scale g v :: vs) x) : InCone (v :: vs) x := by
  rw [InCone] at hx ⊢
  obtain ⟨t,ht,r,hr,rfl⟩ := hx
  refine ⟨t*g,OrderedRing.mul_nonneg ht (by grind),r,hr,?_⟩
  funext i
  simp only [add,scale]
  grind

theorem frontPair (a b c : List Ray) (u v : Ray) :
    (a ++ u :: (b ++ v :: c)).Perm (u :: v :: ((a ++ b) ++ c)) := by
  apply List.perm_middle.trans
  rw [← List.append_assoc]
  exact List.Perm.cons _ List.perm_middle

theorem splitI (a b c : List Ray) (u v w : Ray) (p q g : Int)
    (ok : 0 < p ∧ 0 < q ∧ 0 < g ∧
      ∀ i : Fin 5, p*u i + q*v i = g*w i)
    (x : Point R) (hx : InCone ((a ++ u :: (b ++ v :: c)).map liftI) x) :
    InCone ((a ++ w :: (b ++ v :: c)).map liftI) x ∨
    InCone ((a ++ u :: (b ++ w :: c)).map liftI) x := by
  obtain ⟨hp,hq,hg,h⟩ := ok
  have eq : add (scale (p:R) (liftI u)) (scale (q:R) (liftI v)) =
      scale (g:R) (liftI w) := by
    funext i
    simpa only [add,scale,liftI,Ring.intCast_add,Ring.intCast_mul] using
      congrArg (fun z : Int => (z:R)) (h i)
  have hx' := permute ((frontPair a b c u v).map liftI) x hx
  simp only [List.map_cons] at hx'
  have hs := edge _ _ _ x (p:R) (q:R) (OrderedRing.pos_intCast_of_pos _ hp)
    (OrderedRing.pos_intCast_of_pos _ hq) hx'
  dsimp only at hs
  rw [eq] at hs
  have hg' : 0 < (g:R) := OrderedRing.pos_intCast_of_pos _ hg
  rcases hs with h1 | h2
  · right
    apply permute ((frontPair a b c u w).symm.map liftI)
    exact swap _ _ _ _ (shrink _ _ hg' _ _ (swap _ _ _ _ h1))
  · left
    exact permute ((frontPair a b c w v).symm.map liftI) x (shrink _ _ hg' _ _ h2)

#print axioms splitI
end Cube4Maximum.Subdivision
