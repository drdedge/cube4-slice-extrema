import Geometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace Cube4Maximum
open MeasureTheory

theorem volume_pack3 (s : Set Triple) :
    volume ((fun p : Triple => (WithLp.toLp 2 ![p.1,p.2.1,p.2.2] :
      EuclideanSpace ℝ (Fin 3))) '' s) = volume s := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))
  have he : MeasurePreserving e :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinTwo (fun _ => ℝ))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [← he.measure_preimage_equiv s, ← h.measure_preimage_equiv]
  congr 1
  ext v
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  intro hv
  refine ⟨(v 0,v 1,v 2),hv,?_⟩
  ext i
  fin_cases i <;> rfl

#print axioms volume_pack3
end Cube4Maximum
