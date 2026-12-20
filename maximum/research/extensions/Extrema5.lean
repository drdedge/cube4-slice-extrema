import Section5
import Sort5
import FiveAvg
import SlabVolume

namespace Cube4Maximum
open MeasureTheory

theorem volume_slab5 (a b c d e t : ℝ) (ha : 0 < a)
    (hn : a^2+b^2+c^2+d^2+e^2 = 1) (ht : 0 ≤ t) :
    volume (slabSet ![a,b,c,d,e] t) = ENNReal.ofReal (slab5 a b c d e t) := by
  have unit : ∑ i, (![a,b,c,d,e] i)^2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hn
  rw [slab_coarea _ _ unit ht]
  apply congrArg ENNReal.ofReal
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [hausdorff5 _ _ _ _ _ _ ha hn, ENNReal.toReal_ofReal (section5_nonneg _ _ _ _ _ _ ha)]

private theorem sorted_axis (m : Fin 5 → ℝ) :
    m = ![1,0,0,0,0] ↔ m 0=1 ∧ m 1=0 ∧ m 2=0 ∧ m 3=0 ∧ m 4=0 := by
  simp [funext_iff, Fin.forall_fin_succ]

private theorem tuple5 (m : Fin 5 → ℝ) :
    m = ![m 0,m 1,m 2,m 3,m 4] := by
  funext i
  fin_cases i <;> rfl

private theorem pivot5 (x : Fin 5 → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
    0 < sortedMag x 0 := by
  obtain ⟨ab,bc,cd,de,e,n⟩ := sorted5 x hx
  by_contra! h
  have z (i : Fin 5) : sortedMag x i = 0 := by
    fin_cases i <;> simp <;> linarith
  simp [z] at n

/-- All real unit normals, including those with vanishing coordinates. -/
theorem hausdorff5_min (x : Fin 5 → ℝ) (hx : ∑ i, x i ^ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/10) :
    1 ≤ μHE[4] (sectionSet x t) ∧
      (μHE[4] (sectionSet x t) = 1 ↔ sortedMag x = ![1,0,0,0,0]) := by
  obtain ⟨ab,bc,cd,de,e,n⟩ := sorted5 x hx
  rw [sorted_section, sorted_axis]
  have h := hausdorff5 _ _ _ _ _ t (pivot5 x hx) n
  rw [← tuple5] at h
  rw [h]
  simpa only [ENNReal.ofReal_one] using
    ofReal_min_iff zero_le_one (section5_minimum _ _ _ _ _ t ab bc cd de e n ht hu)

theorem slab5_min (x : Fin 5 → ℝ) (hx : ∑ i, x i ^ 2 = 1)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/10) :
    ENNReal.ofReal t ≤ volume (slabSet x t) ∧
      (volume (slabSet x t) = ENNReal.ofReal t ↔ sortedMag x = ![1,0,0,0,0]) := by
  obtain ⟨ab,bc,cd,de,e,n⟩ := sorted5 x hx
  have h := volume_slab5 _ _ _ _ _ t (pivot5 x hx) n ht.le
  rw [← tuple5] at h
  rw [sorted_slab, sorted_axis, h]
  exact ofReal_min_iff ht.le (slab5_minimum _ _ _ _ _ t ab bc cd de e n ht hu)

#print axioms volume_slab5
#print axioms hausdorff5_min
#print axioms slab5_min
end Cube4Maximum
