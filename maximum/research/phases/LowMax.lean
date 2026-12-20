import PairSection
import LowBound

namespace Cube4Maximum
open MeasureTheory

theorem hausdorff_pair_max_of_bound (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (compare : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 ≤ d →
      a^2+b^2+c^2+d^2 = 1 → graphAt a b c d t ≤ 2/(Real.sqrt (2-t^2)+t) ∧
      (graphAt a b c d t = 2/(Real.sqrt (2-t^2)+t) → c=0)) :
    let r := Real.sqrt (2-t^2)
    let y : Vector4 := ![(r+t)/2,(r-t)/2,0,0]
    let M := ENNReal.ofReal (2/(r+t))
    unitNormal y ∧ μHE[3] (cubeSection y t) = M ∧
      ∀ x : Vector4, unitNormal x →
        μHE[3] (cubeSection x t) ≤ M ∧ (μHE[3] (cubeSection x t) = M ↔ orbit x y) := by
  intro r y M
  have sq : r^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
  have rp : t ≤ r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have ab : (r-t)/2 ≤ (r+t)/2 := by linarith
  have b : 0 ≤ (r-t)/2 := by linarith
  have n : ((r+t)/2)^2+((r-t)/2)^2 = 1 := by nlinarith
  have ny : unitNormal y := by simpa [y,unitNormal,Fin.sum_univ_four] using n
  have ey : volumeAt y t = 2/(r+t) :=
    (PairSection.low ab b n ht (by linarith)).2.2.2.mpr (by ring)
  refine ⟨ny,by rw [hausdorff_section y _ ny,ey],?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mag_sorted x
  have nx := mag_unit x hx
  obtain ⟨bound,zero⟩ := compare _ _ _ _ h₁ h₂ h₃ h₄ nx
  rw [hausdorff_section x t hx]
  refine ⟨ENNReal.ofReal_le_ofReal (by rw [volumeAt_graph x t hx]; exact bound),?_⟩
  unfold M
  rw [ENNReal.ofReal_eq_ofReal_iff (volumeAt_nonneg x t) (by positivity)]
  constructor
  · intro ex
    rw [volumeAt_graph x t hx] at ex
    have c := zero ex
    have d : mag x 3 = 0 := by linarith
    rw [c,d] at ex nx
    norm_num at nx
    have h₂' : 0 ≤ mag x 1 := by linarith
    have hpair : unitNormal ![mag x 0,mag x 1,0,0] := by
      simpa [unitNormal,Fin.sum_univ_four] using nx
    have diff : mag x 0 - mag x 1 = t := by
      apply (PairSection.low h₁ h₂' nx ht (by linarith)).2.2.2.mp
      rw [volumeAt_graph _ t hpair, mag_of_sorted ![mag x 0,mag x 1,0,0] h₁ h₂' le_rfl le_rfl]
      exact ex
    have sum : mag x 0 + mag x 1 = r := by nlinarith
    exact (orbit_sorted_iff x _ _ 0 0 ab b le_rfl le_rfl).mpr
      ⟨by linarith,by linarith,c,d⟩
  · intro h
    rw [← ey, volumeAt_graph x t hx, volumeAt_graph y t ny, (orbit_iff x y).mp h]

/-- The two-coordinate maximum and its complete orbit, including at the centre. -/
theorem hausdorff_low_max (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/9) :
    let r := Real.sqrt (2-t^2)
    let y : Vector4 := ![(r+t)/2,(r-t)/2,0,0]
    let M := ENNReal.ofReal (2/(r+t))
    unitNormal y ∧ μHE[3] (cubeSection y t) = M ∧
      ∀ x : Vector4, unitNormal x →
        μHE[3] (cubeSection x t) ≤ M ∧ (μHE[3] (cubeSection x t) = M ↔ orbit x y) := by
  exact hausdorff_pair_max_of_bound t ht (by linarith)
    (fun a b c d ab bc cd hd hn => low_bound a b c d t ab bc cd hd hn ht hu)

#print axioms hausdorff_low_max
end Cube4Maximum
