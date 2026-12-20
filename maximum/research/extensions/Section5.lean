import Gram5
import GraphBox
import Fubini5
import Rotate

namespace Cube4Maximum
open MeasureTheory Set
noncomputable section

private def intercept (a t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![t/(2*a),0,0,0,0]

private theorem in_params (a b c d e t : ℝ) (ha : 0 < a)
    (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ params5 a b c d e t ↔
    chart5 a b c d e p + intercept a t ∈ sectionSet ![a,b,c,d,e] t := by
  have box (x : ℝ) : |x/2| ≤ 1/2 ↔ |x| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num)]
  simp [params5, sectionSet, chart5, intercept, Fin.forall_fin_succ, Fin.sum_univ_succ, -one_div, -neg_mul, box]
  have h : (-b*p 0-c*p 1-d*p 2-e*p 3)/(2*a) + t/(2*a) =
      (t-b*p 0-c*p 1-d*p 2-e*p 3)/(2*a) := by ring
  rw [h, abs_div, abs_of_pos (by positivity : 0 < 2*a), div_le_iff₀ (by positivity),
    show (1:ℝ)/2*(2*a) = a by ring]
  have eq : a*((t-b*p 0-c*p 1-d*p 2-e*p 3)/(2*a)) +
      (b*(p 0/2)+(c*(p 1/2)+(d*(p 2/2)+e*(p 3/2)))) = t/2 := by
    field_simp
    ring
  tauto

private theorem section_image (a b c d e t : ℝ) (ha : 0 < a) :
    sectionSet ![a,b,c,d,e] t =
      (· + intercept a t) '' (chart5 a b c d e '' params5 a b c d e t) := by
  rw [image_image]
  ext y
  constructor
  · intro hy
    let p : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2*y 1,2*y 2,2*y 3,2*y 4]
    have h := hy.2
    simp [Fin.sum_univ_succ] at h
    have he : chart5 a b c d e p + intercept a t = y := by
      ext i
      fin_cases i <;> simp [chart5, intercept, p]
      field_simp
      linarith
    exact ⟨p, (in_params _ _ _ _ _ _ ha p).mpr (he.symm ▸ hy), he⟩
  · rintro ⟨p,hp,rfl⟩
    exact (in_params _ _ _ _ _ _ ha p).mp hp

theorem section5_nonneg (a b c d e t : ℝ) (ha : 0 < a) :
    0 ≤ section5 a b c d e t := by
  apply div_nonneg _ (by norm_num)
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun _ _ => graphAt_nonneg _ _ _ _ _ ha.le)

/-- The chart computes Euclidean section measure for any positive pivot,
including normals with zero entries in any of the other positions. -/
theorem hausdorff5 (a b c d e t : ℝ) (ha : 0 < a)
    (hn : a^2+b^2+c^2+d^2+e^2 = 1) :
    μHE[4] (sectionSet ![a,b,c,d,e] t) = ENNReal.ofReal (section5 a b c d e t) := by
  have area := (chart5 a b c d e).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (params5 a b c d e t)
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 by simp,
    chart5_norm _ _ _ _ _ ha hn, volume_params5 _ _ _ _ _ _ ha] at area
  rw [section_image _ _ _ _ _ _ ha, (isometry_add_right _).euclideanHausdorffMeasure_image,
    area, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

#print axioms hausdorff5
end
end Cube4Maximum
