import Offset

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 1500000

/-- The extra quadratic check makes the quartic approximation a lower
bound for the diagonal value. Its error factors as a square times a
nonnegative quadratic. -/
theorem crest_compare (l j t v u s : ℝ) (hl : 0 < l) (hj : 0 < j)
    (hs : s ≤ 2) (hu : 0 ≤ 80*j-l)
    (hq : 0 ≤ 2*l^2 + 4*j*l*s - 6*j^2*t^2)
    (hp : 10000*j^3*l*(48*v) ≤
      4*(10000*(j^2*((8+6*t^2)*(l^2+4*j^2))-4*j^3*(l*t*(12+t^2))) -
        20000*(4*j^2-l^2)^2-j^4*u^2)) :
    v ≤ (2-t)^3/3-u^2/10^7 := by
  have q : 0 ≤ 2*(2*j+l)^2-j^2*(8+6*t^2) := by
    linarith only [hq,mul_nonneg (by positivity : 0 ≤ j*l) (sub_nonneg.mpr hs)]
  have e := mul_nonneg (sq_nonneg (l-2*j)) q
  have r := mul_nonneg (show 0 ≤ 4*j - 48/1000*l by linarith)
    (show 0 ≤ j^3*u^2 by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < j^3*l)
  linarith only [hp,e,r]

end Cube4Maximum
