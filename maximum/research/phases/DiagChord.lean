import DiagSlabCheck
import SlabChord

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 2000000

theorem chord_range (a b c d t : ℝ) (hn : a^2+b^2+c^2+d^2=1)
    (r : Ray) (hr : diagSlabNorm r ≤ 40000) :
    diagSlabL (row a b c d t) r / 100 ≤ 2 := by
  have h : (r 0:ℝ)^2+(r 1:ℝ)^2+(r 2:ℝ)^2+(r 3:ℝ)^2 ≤ 40000 := by
    unfold diagSlabNorm at hr
    exact_mod_cast hr
  change ((r 0:ℝ)*a+(r 1:ℝ)*b+(r 2:ℝ)*c+(r 3:ℝ)*d)/100 ≤ 2
  nlinarith only [hn,h,sq_nonneg (200*a-r 0),sq_nonneg (200*b-r 1),
    sq_nonneg (200*c-r 2),sq_nonneg (200*d-r 3)]

theorem chord_cancel (a b c d t L A B g : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 ≤ 16*(a*b*c*d*(1000000*(t*L*(8*1-4*t^2)+300*t^4)+
      (40000*1-L^2)*(A*1+B*t^2)-10000*(1*(a-d)^2))) -
        100000000*(1^2*(192*(a*b*c*d)-192*a*b*c*d*(1-g)))) :
    12*g ≤ t*(L/100)*(8-4*t^2)+3*t^4+(4-(L/100)^2)*(A+B*t^2)/10000-(a-d)^2/10000 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d)
  linarith only [hp]

end Cube4Maximum
