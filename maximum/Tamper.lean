import Maximum
open Cube4Maximum
-- Clearing the positive denominator 10^64 preserves the sign at the upper endpoint.
def cleared (x y : Int) : Int :=
  -4710135234401*x^8 + 22399285811198*x^7*y + 15061168045990*x^6*y^2
  -57518827699218*x^5*y^3 + 66651588321564*x^4*y^4 -11288483097654*x^3*y^5
  -37338612627654*x^2*y^6 + 8584716902346*x*y^7 + 4292358451173*y^8
example : 0 < cleared 53567754 100000000 := by decide +kernel
example : 120778 * 305613000000 > (369114732629 : Nat) * 100000 := by decide +kernel
