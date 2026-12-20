import Integer

namespace Cube4Maximum.Subdivision
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 3000000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def startRays : List Ray :=
  [row 1 0 0 0 0, row 1 1 0 0 0, row 1 1 1 0 0, row 1 1 1 1 0, row 0 0 0 0 1]
def exceptionalRays : List Ray :=
  [row 2 1 1 1 1, row 2 2 1 1 2, row 1 1 1 0 1, row 1 1 1 1 0, row 1 1 1 1 2]
def faceNine : List Ray :=
  [row 2 1 1 1 1, row 1 1 0 0 0, row 1 1 1 0 1, row 1 1 1 1 0, row 2 2 1 1 2]
def faceTwelve : List Ray :=
  [row 1 0 0 0 1, row 2 2 1 1 2, row 1 1 1 0 1, row 2 1 1 1 1, row 1 1 1 1 2]
def emptyRays : List Ray :=
  [row 1 0 0 0 1, row 1 1 0 0 2, row 1 1 1 0 3, row 1 1 1 1 4, row 0 0 0 0 1]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
section
private theorem at0 (a b c d t : Int) : liftI (row a b c d t) 0 = (IntCast.intCast a : R) := rfl
private theorem at1 (a b c d t : Int) : liftI (row a b c d t) 1 = (IntCast.intCast b : R) := rfl
private theorem at2 (a b c d t : Int) : liftI (row a b c d t) 2 = (IntCast.intCast c : R) := rfl
private theorem at3 (a b c d t : Int) : liftI (row a b c d t) 3 = (IntCast.intCast d : R) := rfl
private theorem at4 (a b c d t : Int) : liftI (row a b c d t) 4 = (IntCast.intCast t : R) := rfl
end

theorem sorted_start (x : Point R) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3) (ht : 0 ≤ x 4) :
    InCone (startRays.map liftI) x := by
  simp only [startRays,List.map_cons,List.map_nil,InCone]
  refine ⟨x 0-x 1,by grind,_,⟨x 1-x 2,by grind,_,⟨x 2-x 3,by grind,_,
    ⟨x 3,hd,_,⟨x 4,ht,zero,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,?_⟩
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp only [add,scale,zero,at0,at1,at2,at3,at4] <;> grind

theorem exceptional_cases (x : Point R) (hx : InCone (exceptionalRays.map liftI) x) :
    (x 0+x 1-x 2-x 3 < x 4 ∧ x 4 < -x 0+x 1+x 2+x 3) ∨
    InCone (faceNine.map liftI) x ∨ InCone (faceTwelve.map liftI) x := by
  simp only [exceptionalRays,List.map_cons,List.map_nil,InCone] at hx
  rcases hx with ⟨a,ha,_,⟨b,hb,_,⟨c,hc,_,⟨d,hd,_,⟨e,he,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  by_cases h : e = 0
  · right; left
    simp only [faceNine,List.map_cons,List.map_nil,InCone]
    refine ⟨a,ha,_,⟨0,by grind,_,⟨c,hc,_,⟨d,hd,_,⟨b,hb,zero,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,?_⟩
    funext i
    simp only [add,scale,zero,h]
    grind
  by_cases g : d = 0
  · right; right
    simp only [faceTwelve,List.map_cons,List.map_nil,InCone]
    refine ⟨0,by grind,_,⟨b,hb,_,⟨c,hc,_,⟨a,ha,_,⟨e,he,zero,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,?_⟩
    funext i
    simp only [add,scale,zero,g]
    grind
  left
  simp only [add,scale,zero,at0,at1,at2,at3,at4]
  grind

private theorem empty_bounds (x : Point R) (hx : InCone (emptyRays.map liftI) x) :
    0 ≤ x 3 ∧ x 3 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ x 4 := by
  simp only [emptyRays,List.map_cons,List.map_nil,InCone] at hx
  rcases hx with ⟨a,ha,_,⟨b,hb,_,⟨c,hc,_,⟨d,hd,_,⟨e,he,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  simp only [add,scale,zero,at0,at1,at2,at3,at4]
  grind

theorem empty_impossible (x : Point R) (hx : InCone (emptyRays.map liftI) x)
    (hn : x ≠ zero) (he : H x x = 0) : False := by
  obtain ⟨hd,hc,hb,ha,ht⟩ := empty_bounds x hx
  have pos : 0 < x 4 := by
    apply Classical.byContradiction; intro h
    apply hn
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => simp only [zero]; grind
  have sq (a : R) (h : 0 ≤ a) (k : a ≤ x 4) : a*a ≤ x 4*x 4 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ x 4-a by grind) (show 0 ≤ x 4+a by grind)
    grind
  have s0 := sq (x 0) (by grind) ht
  have s1 := sq (x 1) (by grind) (by grind)
  have s2 := sq (x 2) (by grind) (by grind)
  have s3 := sq (x 3) hd (by grind)
  have := OrderedRing.mul_pos pos pos
  unfold H at he
  grind

#print axioms sorted_start
#print axioms exceptional_cases
#print axioms empty_impossible
end Cube4Maximum.Subdivision
