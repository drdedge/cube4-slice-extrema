import Geometry
import Formula

namespace Cube4Maximum.IntervalA
set_option maxHeartbeats 1000000

-- The two distinct directions agree at the upper transition.
theorem ties : ∃ x y : Vector4, unitNormal x ∧ unitNormal y ∧ ¬orbit x y ∧
    volumeAt x (1/Real.sqrt 13) = Real.sqrt 13 / 3 ∧
    volumeAt y (1/Real.sqrt 13) = Real.sqrt 13 / 3 := by
  let t : ℝ := 1 / Real.sqrt 13
  have ht : 0 < t := by unfold t; positivity
  have ts : t^2 = 1/13 := by
    unfold t
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have et : Real.sqrt 13 = 1 / t := by unfold t; simp
  let x : Vector4 := ![3*t, 2*t, 0, 0]
  let y : Vector4 := ![2*t, 2*t, 2*t, t]
  have hx : unitNormal x := by
    rw [unitNormal, Fin.sum_univ_four]
    change (3*t)^2 + (2*t)^2 + (0:ℝ)^2 + 0^2 = 1
    linarith
  have hy : unitNormal y := by
    rw [unitNormal, Fin.sum_univ_four]
    change (2*t)^2 + (2*t)^2 + (2*t)^2 + t^2 = 1
    linarith
  have mx : mag x = x :=
    mag_of_sorted x (show 2*t ≤ 3*t by linarith) (show 0 ≤ 2*t by linarith) le_rfl le_rfl
  have my : mag y = y :=
    mag_of_sorted y le_rfl le_rfl (show t ≤ 2*t by linarith) ht.le
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · rw [orbit_iff,mx,my]
    intro eq
    have h : 3*t = 2*t := congrFun eq 0
    linarith
  · rw [volumeAt_graph x _ hx,mx]
    change graphAt (3*t) (2*t) 0 0 t = _
    have hw : width (3*t) (2*t) (-t) = 2 := by
      rw [width_eq _ _ _ (by positivity) (by positivity),max_eq_left (by linarith),
        max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
      field_simp
      ring
    simp only [graphAt,zero_mul,add_zero,hw,intervalIntegral.integral_const,smul_eq_mul]
    rw [et]
    field_simp
    ring
  · rw [volumeAt_graph y _ hy,my]
    change graphAt (2*t) (2*t) (2*t) t t = _
    have he := graph_chamber (2*t) (2*t) (2*t) t t le_rfl le_rfl (by linarith)
      ht ht (by linarith) (by linarith)
    apply mul_left_cancel₀ (by positivity : 48*(2*t)*(2*t)*(2*t)*t ≠ 0)
    rw [← he,et]
    unfold chamber
    field_simp
    ring

#print axioms ties
end Cube4Maximum.IntervalA
