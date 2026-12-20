import Transfer
namespace Cube4Maximum.Subdivision
def v5 (a b c d t : Rat) : Point Rat := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => t

def chamber13 : List (Point Rat) :=
  [v5 1 1 1 1 0,v5 1 1 1 (-1) 0,v5 1 1 (-1) 1 0,v5 1 1 (-1) (-1) 0,
   v5 1 (-1) 1 1 0,v5 1 (-1) 1 (-1) 0,v5 (-1) 1 1 1 0]

def cone371 :=
  [v5 46 32 29 3 12,v5 48 34 29 3 12,v5 38 28 25 3 12,
   v5 50 36 31 5 12,v5 32 22 19 3 12]

def oneTest := verify (forms chamber13) (.leaf (.lower 0)) cone371

set_option maxHeartbeats 1200000 in
theorem oneOK : oneTest = true := by decide +kernel
def inactive13 := [
  v5 1 (-1) (-1) 1 0, v5 1 (-1) (-1) (-1) 0,
  v5 (-1) 1 1 (-1) 0, v5 (-1) 1 (-1) 1 0, v5 (-1) 1 (-1) (-1) 0,
  v5 (-1) (-1) 1 1 0, v5 (-1) (-1) 1 (-1) 0,
  v5 (-1) (-1) (-1) 1 0, v5 (-1) (-1) (-1) (-1) 0]

theorem signsOK : raySigns cone371 chamber13 true = true ∧
    raySigns cone371 inactive13 false = true := by decide +kernel

theorem feasibleCrossing :
    H (v5 46 32 29 3 12) (v5 46 32 29 3 12) < 0 ∧
    H (v5 32 22 19 3 12) (v5 32 22 19 3 12) > 0 := by decide +kernel

theorem rejectWrongSign : raySigns cone371 chamber13 false = false := by decide +kernel
#print axioms oneOK
open Lean.Grind
variable {R : Type} [Field R] [IsCharP R 0] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R] [DecidableLT R]

-- Quantification is over the whole cone in the target ordered field.
-- The certificate is checked on rational generators only.
theorem cone371_bound (x : Point R) (hx : InCone (cone371.map liftPt) x)
    (hn : x ≠ zero) (eq : H x x = 0) :
    10000000 * total (chamber13.map liftPt ++ inactive13.map liftPt) x ≤
      48*27*120778*x 0*x 1*x 2*x 3 :=
  local_bound _ _ _ _ (lift_ok cone371 chamber13 oneOK)
    (lift_signs _ _ true signsOK.1) (lift_signs _ _ false signsOK.2) x hx hn eq

#print axioms cone371_bound
end Cube4Maximum.Subdivision
