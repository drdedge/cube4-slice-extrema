import SlabRaw
import SlabFormula
import Walls

namespace Cube4Maximum.Subdivision

/-- Wall signs certified on integer generators hold on their cone. At a zero
wall both fourth powers vanish, so either assignment gives the same sum. -/
theorem slabWallTotal (vs ss : List Ray)
    (ha : intSigns vs (ss.filter (litRay vs)) true = true)
    (hb : intSigns vs (ss.filter fun s => !(litRay vs s)) false = true)
    (x : Point ℝ) (hx : InCone (vs.map liftI) x) (hn : x ≠ zero) :
    slabNum (ss.map liftI) x = slabRaw ((ss.filter (litRay vs)).map liftI) x := by
  have sign (s : Point ℝ) (k : ℝ)
      (h : ∀ v ∈ vs.map liftI, 0 ≤ k * wall s v) : 0 ≤ k * wall s x := by
    have lin : Linear (fun v => k * wall s v) := by
      constructor
      · simp [wall,zero]
      · intro t v r
        simp only [wall,add,scale]
        ring
    exact (extend _ lin false _ (fun v hv => ⟨h v hv, by simp⟩) x hx hn).1
  replace ha := raySignsI (R := ℝ) _ _ _ ha
  replace hb := raySignsI (R := ℝ) _ _ _ hb
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hs : litRay vs s <;>
      simp [hs,raySigns,List.all_eq_true] at ha hb ih
    · have h : wall (liftI s) x ≤ 0 := by
        simpa using sign (liftI s) (-1) (by simpa using hb.1)
      simp [hs, slabNum, ramp, max_eq_right h, ih ha hb.2]
    · have h : 0 ≤ wall (liftI s) x := by
        simpa using sign (liftI s) 1 (by simpa using ha.1)
      simp [hs, slabNum, slabRaw, ramp, max_eq_left h, ih ha.2 hb]

#print axioms slabWallTotal
end Cube4Maximum.Subdivision
