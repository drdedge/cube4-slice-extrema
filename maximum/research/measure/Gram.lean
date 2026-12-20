import Geometry
import Mathlib.Analysis.InnerProductSpace.NormDet

namespace Cube4Maximum
noncomputable section
set_option maxHeartbeats 1500000

def embed3 (p : Triple) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p.1,p.2.1,p.2.2]
def embed4 (v : Vector4) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 v

private def col (x : Vector4) (u : Quad) := embed4 ((align x).symm (pack u))
private def a₀ (x : Vector4) : Quad := (-mag x 1/(2*mag x 0),1/2,0,0)
private def a₁ (x : Vector4) : Quad := (-mag x 2/(2*mag x 0),0,1/2,0)
private def a₂ (x : Vector4) : Quad := (-mag x 3/(2*mag x 0),0,0,1/2)

def chartLinear (x : Vector4) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := p 0 • col x (a₀ x) + p 1 • col x (a₁ x) + p 2 • col x (a₂ x)
  map_add' p q := by simp only [PiLp.add_apply,add_smul]; abel
  map_smul' c p := by simp [smul_add,mul_smul]

theorem chartLinear_apply (x : Vector4) (t : ℝ) (p : Triple) :
    embed4 (sliceChartAt x t p) = chartLinear x (embed3 p) + embed4 (sliceChartAt x t 0) := by
  unfold sliceChartAt
  rw [chartAt_affine]
  simp only [map_add,map_smul]
  change col x (chartAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) t 0 0 0) +
    p.1 • col x (a₀ x) + p.2.1 • col x (a₁ x) + p.2.2 • col x (a₂ x) =
    p.1 • col x (a₀ x) + p.2.1 • col x (a₁ x) + p.2.2 • col x (a₂ x) +
    col x (chartAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) t 0 0 0)
  abel

private theorem col_inner (x : Vector4) (p q : Quad) :
    inner ℝ (col x p) (col x q) = dotQuad p q := by
  rw [PiLp.inner_apply,← chart_dot x]
  apply Finset.sum_congr rfl
  intro i _
  simp [col,embed4,mul_comm]

theorem chartLinear_norm (x : Vector4) :
    (chartLinear x).normDet = chartJac (mag x 0) (mag x 1) (mag x 2) (mag x 3) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have e0 : chartLinear x (b 0) = col x (a₀ x) := by
    simp [b, chartLinear, EuclideanSpace.basisFun_apply]
  have e1 : chartLinear x (b 1) = col x (a₁ x) := by
    simp [b, chartLinear, EuclideanSpace.basisFun_apply]
  have e2 : chartLinear x (b 2) = col x (a₂ x) := by
    simp [b, chartLinear, EuclideanSpace.basisFun_apply]
  have h := (chartLinear x).normDet_sq_eq_det_gram b
  change (chartLinear x).normDet ^ 2 = _ at h
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.gram_apply,e0,e1,e2,col_inner] at h
  change _ = Real.sqrt (gramDet (a₀ x) (a₁ x) (a₂ x))
  rw [← Real.sqrt_sq (chartLinear x).normDet_nonneg, h]
  unfold gramDet
  congr 1
  ring

#print axioms chartLinear_norm
#print axioms chartLinear_apply
end
end Cube4Maximum
