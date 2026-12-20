import Domain
import Gram
import Fubini3
import Pack3

namespace Cube4Maximum
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1000000

/-- The Euclidean three-dimensional Hausdorff measure of the actual
section in four-space agrees with the affine-chart integral. -/
theorem hausdorff_section (x : Vector4) (t : ℝ) (hx : unitNormal x) :
    μHE[3] (cubeSection x t) = ENNReal.ofReal (volumeAt x t) := by
  classical
  let S := parameterSet x t
  let b := embed4 (sliceChartAt x t 0)
  have hset : cubeSection x t =
      (fun v => v + b) '' (chartLinear x '' (embed3 '' S)) := by
    rw [cubeSection_image x t hx, image_image, image_image]
    exact congrArg (fun f => f '' S) (funext (chartLinear_apply x t))
  have hv : volume (embed3 '' S) = volume S := volume_pack3 S
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have factor := (chartLinear x).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (embed3 '' S)
  rw [hdim, chartLinear_norm,hv] at factor
  rw [hset, (isometry_add_right b).euclideanHausdorffMeasure_image, factor,
    volume_triple S (parameterSet_measurable x t) (parameterSet_box x t hx)]
  unfold volumeAt chartJac
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp only [S,indicator,parameterSet,mem_ofPred_eq]

theorem hausdorff_real (x : Vector4) (t : ℝ) (hx : unitNormal x) :
    (μHE[3] (cubeSection x t)).toReal = volumeAt x t := by
  rw [hausdorff_section x t hx,ENNReal.toReal_ofReal (volumeAt_nonneg x t)]

theorem hausdorff_fixed (x : Vector4) (hx : unitNormal x) :
    μHE[3] (cubeSection x (27/100)) = ENNReal.ofReal (sliceVolume x) := by
  rw [hausdorff_section x _ hx, volumeAt_fixed]

#print axioms hausdorff_section
#print axioms hausdorff_fixed
end
end Cube4Maximum
