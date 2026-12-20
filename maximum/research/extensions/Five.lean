import Offset

namespace Cube4Maximum
noncomputable section

/-- Slice the graph chart in its last coordinate, scaled to [-1,1].
The leading coordinate a is the graph pivot. -/
def section5 (a b c d e t : ℝ) :=
  (∫ z in (-1:ℝ)..1, graphAt a b c d (t-e*z))/2

def slab5 (a b c d e t : ℝ) := ∫ s in (0:ℝ)..t, section5 a b c d e s

end
end Cube4Maximum
