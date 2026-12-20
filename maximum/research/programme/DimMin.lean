import Coarea
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace Cube4Maximum
open MeasureTheory Set
noncomputable section
variable {n : ℕ}

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def liftGraph (x : Fin (n+1) → ℝ) : Space n →ₗ[ℝ] Space (n+1) where
  toFun y := WithLp.toLp 2 (Fin.cons (-(∑ i : Fin n, x i.succ * y i) / x 0) y.ofLp)
  map_add' p q := by
    ext i
    cases i using Fin.cases <;> simp [mul_add, Finset.sum_add_distrib, add_div, add_comm]
  map_smul' c p := by
    ext i
    cases i using Fin.cases <;> simp [mul_left_comm _ c, ← Finset.mul_sum]
    ring

private theorem lift_norm (x : Fin (n+1) → ℝ) (hx : ∑ i, x i ^ 2 = 1) (hp : 0 < x 0) :
    (liftGraph x).normDet = 1 / x 0 := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let v (i : Fin n) := x i.succ / x 0
  have h := (liftGraph x).normDet_sq_eq_det_gram B
  have gram : Matrix.gram ℝ (fun i => liftGraph x (B i)) =
      1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit v := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_succ]
    simp [liftGraph, B, EuclideanSpace.basisFun_apply, Matrix.mul_apply, v,
      Matrix.one_apply, Pi.single_apply, mul_ite]
    split <;> ring
  rw [gram, Matrix.det_one_add_replicateCol_mul_replicateRow] at h
  apply (sq_eq_sq₀ (liftGraph x).normDet_nonneg (by positivity)).mp
  rw [Fin.sum_univ_succ] at hx
  change (liftGraph x).normDet ^ 2 = _ at h
  rw [h]
  simp only [dotProduct, v, ← pow_two, div_pow, ← Finset.sum_div]
  field_simp
  linarith

private def box (n : ℕ) : Set (Space n) := {p | ∀ i, |p i| ≤ 1/2}

private theorem box_volume : volume (box n) = 1 := by
  let e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  let u : Fin n → ℝ := fun _ => 1/2
  have eq : box n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Icc (-u) u := by
    ext p
    simp [box, u, abs_le, Pi.le_def, forall_and]
  rw [eq, e.measure_preimage_equiv, Real.volume_Icc_pi]
  norm_num [u]

/-- In any dimension, the whole base cube projects onto the section when
the pivot dominates the other coordinates and the offset. -/
theorem section_plateau (x : Fin (n+1) → ℝ) (t : ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hp : 0 < x 0)
    (h : |t| + ∑ i : Fin n, |x i.succ| ≤ x 0) :
    μHE[n] (sectionSet x t) = ENNReal.ofReal (1 / x 0) := by
  let b : Space (n+1) := WithLp.toLp 2 (Fin.cons (t/2/x 0) (fun _ => 0))
  have eq : sectionSet x t = (· + b) '' (liftGraph x '' box n) := by
    rw [image_image]
    ext y
    constructor
    · rintro ⟨hy,hs⟩
      rw [Fin.sum_univ_succ] at hs
      refine ⟨WithLp.toLp 2 (fun i : Fin n => y i.succ), fun i => hy i.succ, ?_⟩
      ext i
      cases i using Fin.cases <;> simp [liftGraph, b]
      field_simp
      linarith
    · rintro ⟨p,hp',rfl⟩
      constructor
      · intro i
        cases i using Fin.cases with
        | succ j => simpa [liftGraph, b] using hp' j
        | zero =>
          have bound : |∑ i : Fin n, x i.succ * p i| ≤ (∑ i : Fin n, |x i.succ|) * (1/2) := by
            rw [Finset.sum_mul]
            apply (Finset.abs_sum_le_sum_abs _ _).trans
            exact Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hp' i) (abs_nonneg _)
          simp [liftGraph, b, ← add_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
          apply (abs_add_le _ _).trans
          rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          linarith
      · rw [Fin.sum_univ_succ]
        simp [liftGraph,b]
        field_simp
        ring
  have area := (liftGraph x).euclideanHausdorffMeasure_image_eq_normDet_mul_volume (box n)
  rw [show Module.finrank ℝ (Space n) = n by simp [Space], lift_norm x hx hp,
    box_volume, mul_one] at area
  rw [eq, (isometry_add_right b).euclideanHausdorffMeasure_image, area]

/-- Sharp comparison and equality on the dominant-coordinate region. -/
theorem plateau_minimum (x : Fin (n+1) → ℝ) (t : ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hp : 0 < x 0)
    (h : |t| + ∑ i : Fin n, |x i.succ| ≤ x 0) :
    1 ≤ μHE[n] (sectionSet x t) ∧
      (μHE[n] (sectionSet x t) = 1 ↔ ∀ i : Fin n, x i.succ = 0) := by
  rw [section_plateau x t hx hp h, ← ENNReal.ofReal_one]
  rw [Fin.sum_univ_succ] at hx
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (x (Fin.succ i)))
  constructor
  · exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr (by nlinarith))
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by norm_num), div_eq_iff hp.ne']
  constructor
  · intro e i
    have hl : x i.succ ^ 2 ≤ ∑ j : Fin n, x j.succ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin n => x j.succ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  · intro z
    simp [z] at hx
    rcases hx with e | e <;> linarith

theorem slab_plateau_dim (x : Fin (n+1) → ℝ) (t : ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hp : 0 < x 0) (ht : 0 ≤ t)
    (h : t + ∑ i : Fin n, |x i.succ| ≤ x 0) :
    volume (slabSet x t) = ENNReal.ofReal (t / x 0) := by
  rw [slab_coarea x t hx ht]
  apply congrArg ENNReal.ofReal
  calc
    _ = ∫ _ in (0:ℝ)..t, 1 / x 0 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro s hs
      dsimp only
      rw [section_plateau x s hx hp (by rw [abs_of_nonneg hs.1]; linarith [hs.2]),
        ENNReal.toReal_ofReal (by positivity)]
    _ = _ := by simp [div_eq_mul_inv]

#print axioms section_plateau
#print axioms plateau_minimum
#print axioms slab_plateau_dim
end
end Cube4Maximum
