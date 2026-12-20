import Geometry
import Mathlib.Analysis.InnerProductSpace.NormDet

namespace Cube4Maximum
open MeasureTheory Set
noncomputable section

/-- The actual hyperplane section, in the Euclidean metric. -/
def cubeSection (x : Vector4) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | (∀ i, |y i| ≤ 1/2) ∧ ∑ i, x i * y i = t/2}

def parameterSet (x : Vector4) (t : ℝ) : Set Triple :=
  {p | ∀ i, |sliceChartAt x t p i| ≤ 1/2}

theorem parameterSet_measurable (x : Vector4) (t : ℝ) :
    MeasurableSet (parameterSet x t) := by
  have he : parameterSet x t = {p : Triple |
      inCube (chartAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) t p.1 p.2.1 p.2.2)} :=
    Set.ext (sliceChartAt_cube x t)
  rw [he]
  apply IsClosed.measurableSet
  simp only [inCube,chartAt,Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop

theorem parameterSet_box (x : Vector4) (t : ℝ) (hx : unitNormal x) :
    ∀ p ∈ parameterSet x t, |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1 := by
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have ha : 0 < mag x 0 := by
    by_contra! h
    rw [show mag x 0 = 0 by linarith,show mag x 1 = 0 by linarith,
        show mag x 2 = 0 by linarith,show mag x 3 = 0 by linarith] at hn
    norm_num at hn
  intro p hp
  obtain ⟨h1,h2,h3,_⟩ :=
    (chartAt_cube _ _ _ _ _ _ _ _ ha).mp ((sliceChartAt_cube x t p).mp hp)
  exact ⟨h1,h2,h3⟩

theorem cubeSection_image (x : Vector4) (t : ℝ) (hx : unitNormal x) :
    cubeSection x t =
      (fun p => (WithLp.toLp 2 (sliceChartAt x t p) : EuclideanSpace ℝ (Fin 4))) ''
        parameterSet x t := by
  have h := sliceChartAt_bijective x t hx
  ext y
  constructor
  · rintro ⟨hc,hp⟩
    obtain ⟨p,_,e⟩ := h.surjOn (show WithLp.ofLp y ∈
      {v : Vector4 | ∑ i, x i * v i = t/2} from hp)
    refine ⟨p,?_,?_⟩
    · change ∀ i, |sliceChartAt x t p i| ≤ 1/2
      rw [e]
      exact hc
    · exact congrArg (WithLp.toLp 2) e
  · rintro ⟨p,hp,rfl⟩
    exact ⟨hp,h.mapsTo (mem_univ p)⟩

theorem volumeAt_nonneg (x : Vector4) (t : ℝ) : 0 ≤ volumeAt x t := by
  unfold volumeAt
  apply mul_nonneg (Real.sqrt_nonneg _)
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro z _
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro y _
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro w _
  split <;> norm_num

end
end Cube4Maximum
