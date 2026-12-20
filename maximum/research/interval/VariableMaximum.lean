import Reduce
import Transition
import Upper
import Tie

namespace Cube4Maximum.IntervalA

/-- Classify all maximisers, including the first tie, up to the upper
transition. The open right endpoint is treated separately below. -/
theorem variable_maximum :
    ∃ τ : ℝ, 2581852/10000000 < τ ∧ τ < 2581853/10000000 ∧
      phase τ ∧ (∀ σ, phase σ → σ = τ) ∧
      ∀ t : ℝ, τ < t → t < 1 / Real.sqrt 13 →
        ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧ Q u (branchS t u) = 0 ∧
          unitNormal (optimalNormal u) ∧ volumeAt (optimalNormal u) t = branchVolume t u ∧
          ∀ x : Vector4, unitNormal x → volumeAt x t ≤ branchVolume t u ∧
            (volumeAt x t = branchVolume t u ↔ orbit x (optimalNormal u)) := by
  obtain ⟨τ,hl,_,ph⟩ := phase_of_reduction reduce_max
  exact ⟨τ,ph.bracket.1,ph.bracket.2,ph,fun _ h => h.unique ph,ph.wins_above hl⟩

/-- At the upper endpoint two distinct orbits attain the global bound.
This statement does not classify all ties at that endpoint. -/
theorem upper_tie :
    (∀ x : Vector4, unitNormal x → volumeAt x (1/Real.sqrt 13) ≤ Real.sqrt 13 / 3) ∧
    ∃ x y : Vector4, unitNormal x ∧ unitNormal y ∧ ¬orbit x y ∧
      volumeAt x (1/Real.sqrt 13) = Real.sqrt 13 / 3 ∧
      volumeAt y (1/Real.sqrt 13) = Real.sqrt 13 / 3 := by
  obtain ⟨τ,hl,hr,ph⟩ := phase_of_reduction reduce_max
  exact ⟨upper_endpoint τ hl hr ph,ties⟩

#print axioms variable_maximum
#print axioms upper_tie
end Cube4Maximum.IntervalA
