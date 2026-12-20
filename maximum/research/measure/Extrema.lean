import Hausdorff
import Minimum
import VariableMaximum

namespace Cube4Maximum
open MeasureTheory

theorem hausdorff_maximum :
    ∃ u : ℝ, 53567753/100000000 < u ∧ u < 53567754/100000000 ∧ poly u = 0 ∧
      unitNormal (optimalNormal u) ∧
      μHE[3] (cubeSection (optimalNormal u) (27/100)) = ENNReal.ofReal (branchVolume u) ∧
      ∀ x : Vector4, unitNormal x →
        μHE[3] (cubeSection x (27/100)) ≤ ENNReal.ofReal (branchVolume u) ∧
        (μHE[3] (cubeSection x (27/100)) = ENNReal.ofReal (branchVolume u) ↔
          orbit x (optimalNormal u)) := by
  obtain ⟨u,l,h,p,n,e,m⟩ := global_maximum
  have pos : 0 ≤ branchVolume u := e ▸ (show 0 ≤ sliceVolume (optimalNormal u) from
    volumeAt_nonneg _ (27/100))
  refine ⟨u,l,h,p,n,?_,?_⟩
  · rw [hausdorff_fixed _ n,e]
  intro x hx
  rw [hausdorff_fixed x hx]
  obtain ⟨b,iff⟩ := m x hx
  exact ⟨ENNReal.ofReal_le_ofReal b,
    (ENNReal.ofReal_eq_ofReal_iff (volumeAt_nonneg x (27/100)) pos).trans iff⟩

theorem hausdorff_minimum (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ Real.sqrt 2-1) :
    (∃ x : Vector4, unitNormal x ∧ μHE[3] (cubeSection x t) = 1) ∧
    ∀ x : Vector4, unitNormal x → 1 ≤ μHE[3] (cubeSection x t) := by
  obtain ⟨⟨x,n,e⟩,m⟩ := minimum_first_interval t ht hu
  refine ⟨⟨x,n,?_⟩,?_⟩
  · rw [hausdorff_section x t n,e,ENNReal.ofReal_one]
  intro y ny
  rw [hausdorff_section y t ny,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (m y ny)

theorem hausdorff_branch :
    ∃ τ : ℝ, 2581852/10000000 < τ ∧ τ < 2581853/10000000 ∧
    ∀ t : ℝ, τ < t → t < 1 / Real.sqrt 13 →
      ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧ Q u (IntervalA.branchS t u) = 0 ∧
        unitNormal (optimalNormal u) ∧
        μHE[3] (cubeSection (optimalNormal u) t) = ENNReal.ofReal (IntervalA.branchVolume t u) ∧
        ∀ x : Vector4, unitNormal x →
          μHE[3] (cubeSection x t) ≤ ENNReal.ofReal (IntervalA.branchVolume t u) ∧
          (μHE[3] (cubeSection x t) = ENNReal.ofReal (IntervalA.branchVolume t u) ↔
            orbit x (optimalNormal u)) := by
  obtain ⟨τ,l,h,_,_,m⟩ := IntervalA.variable_maximum
  refine ⟨τ,l,h,?_⟩
  intro t ht hu
  obtain ⟨u,l1,h1,q,n,e,b⟩ := m t ht hu
  have pos : 0 ≤ IntervalA.branchVolume t u := e ▸ volumeAt_nonneg (optimalNormal u) t
  refine ⟨u,l1,h1,q,n,?_,?_⟩
  · rw [hausdorff_section _ t n,e]
  intro x hx
  rw [hausdorff_section x t hx]
  obtain ⟨bd,iff⟩ := b x hx
  exact ⟨ENNReal.ofReal_le_ofReal bd,
    (ENNReal.ofReal_eq_ofReal_iff (volumeAt_nonneg x t) pos).trans iff⟩

#print axioms hausdorff_maximum
#print axioms hausdorff_minimum
#print axioms hausdorff_branch
end Cube4Maximum
