import Subdivision

namespace Cube4Maximum.Subdivision
def axis (i : Fin 5) : Point Rat := fun j => if i = j then 1 else 0
def rays := [axis 0,axis 1]
def L (x : Point Rat) := x 0 - x 1
def exampleForms : Test Rat → Polar Rat
  | .lower _ => fun a b c d => L a * L b * L c * L d
  | _ => fun _ _ _ _ => 0

def good : Tree Rat := .branch 0 0 1 1 (.leaf (.lower 0)) (.leaf (.lower 0))

theorem accepted : verify exampleForms good rays = true := by decide +kernel
theorem noSplit : verify exampleForms (.leaf (.lower 0)) rays = false := by decide +kernel
theorem badWeight : verify exampleForms
    (.branch 0 0 1 2 (.leaf (.lower 0)) (.leaf (.lower 0))) rays = false := by decide +kernel

theorem sample (x : Point Rat) (hx : InCone rays x) (hn : x ≠ zero) :
    0 ≤ (x 0 - x 1)^4 := by
  refine bound exampleForms ?_ (fun y => (y 0 - y 1)^4) (fun _ => 0) ?_ good rays accepted x hx hn rfl
  · intro tag a b c
    cases tag <;> simp only [Linear,exampleForms,L,add,zero,scale] <;> grind
  · intro y _
    simp only [exampleForms,L]
    grind
#print axioms sample
end Cube4Maximum.Subdivision
