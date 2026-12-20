import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.NormDet

namespace Cube4Maximum
open MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} (x : Fin (n+1) → ℝ)

def sectionSet (t : ℝ) : Set (EuclideanSpace ℝ (Fin (n+1))) :=
  {y | (∀ i, |y i| ≤ 1/2) ∧ ∑ i, x i * y i = t/2}

def slabSet (t : ℝ) : Set (EuclideanSpace ℝ (Fin (n+1))) :=
  {y | (∀ i, |y i| ≤ 1/2) ∧ |∑ i, x i * y i| ≤ t/2}

theorem section_even (s : ℝ) :
    μHE[n] (sectionSet x (-s)) = μHE[n] (sectionSet x s) := by
  have h : sectionSet x (-s) = Neg.neg '' sectionSet x s := by
    ext y
    rw [Set.mem_image_iff_of_inverse neg_neg neg_neg]
    simp [sectionSet, Finset.sum_neg_distrib, neg_div, neg_eq_iff_eq_neg]
  rw [h, isometry_neg.euclideanHausdorffMeasure_image]

/-- Reflect the first basis vector onto the unit normal. -/
theorem rotation (hx : ∑ i, x i ^ 2 = 1) :
    ∃ R : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1)),
      ∀ v, ∑ i, x i * R v i = v 0 := by
  let u := EuclideanSpace.single (0 : Fin (n+1)) (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 x
  have h : ‖u‖ = ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq w]
    change ‖u‖ ^ 2 = ∑ i, x i ^ 2
    simp [u, hx]
  let R := (ℝ ∙ (u - w))ᗮ.reflection
  have hu : R u = w := Submodule.reflection_sub h
  refine ⟨R, fun v => ?_⟩
  calc
    _ = ⟪R v, w⟫ := by simp [PiLp.inner_apply,w]
    _ = ⟪v, u⟫ := by rw [← hu, R.inner_map_map]
    _ = v 0 := by simp [u, EuclideanSpace.inner_single_right]

end Cube4Maximum
