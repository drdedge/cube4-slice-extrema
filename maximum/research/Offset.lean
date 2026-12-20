import Global
import Scaling
namespace Cube4Maximum
open Subdivision
noncomputable section

def graphAt (a b c d t : ℝ) :=
  (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, width a b (-t+d*z+c*y))/(8*a)

theorem graphAt_fixed (a b c d : ℝ) :
    graphAt a b c d (27/100) = graphValue a b c d := by
  unfold graphAt graphValue width
  rw [neg_div]
end
end Cube4Maximum
