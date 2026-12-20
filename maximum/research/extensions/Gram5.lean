import Gram
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Cube4Maximum
noncomputable section

def chart5 (a b c d e : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun p := WithLp.toLp 2 ![(-b*p 0-c*p 1-d*p 2-e*p 3)/(2*a),p 0/2,p 1/2,p 2/2,p 3/2]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 2000000 in
theorem chart5_norm (a b c d e : ℝ) (ha : 0 < a) (hn : a^2+b^2+c^2+d^2+e^2 = 1) :
    (chart5 a b c d e).normDet = 1/(16*a) := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let v : Fin 4 → ℝ := ![b/a,c/a,d/a,e/a]
  have h := (chart5 a b c d e).normDet_sq_eq_det_gram B
  have hg : Matrix.gram ℝ (fun i => chart5 a b c d e (B i)) =
      (1/4 : ℝ) • (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit v) := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, B,
        EuclideanSpace.basisFun_apply, chart5, Matrix.mul_apply, v] <;> ring
  rw [hg, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow] at h
  simp [dotProduct, Fin.sum_univ_succ, v] at h
  apply (sq_eq_sq₀ (chart5 a b c d e).normDet_nonneg (by positivity)).mp
  rw [h]
  field_simp
  linarith

#print axioms chart5_norm
end
end Cube4Maximum
