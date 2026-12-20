import Offset
namespace Cube4Maximum.Subdivision

/-- Signed fourth powers on the active side of each wall. -/
noncomputable def slabRaw : List (Point ℝ) → Point ℝ → ℝ
  | [], _ => 0
  | s::ss, x => s 0*s 1*s 2*s 3 * (wall s x)^4 + slabRaw ss x

end Cube4Maximum.Subdivision
