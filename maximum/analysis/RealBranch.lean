import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Maximum
import Roots

namespace Cube4Maximum
noncomputable section

theorem real_roots :
    ∃ a b : ℝ, 53567753/100000000 < a ∧ a < 53567754/100000000 ∧
      89997/100000 < b ∧ b < 89998/100000 ∧ poly a = 0 ∧ poly b = 0 := by
  have hc : Continuous (fun x : ℝ => poly x) := by unfold poly; fun_prop
  have h1 : 0 < poly (53567753/100000000 : ℝ) := by unfold poly; norm_num
  have h2 : poly (53567754/100000000 : ℝ) < 0 := by unfold poly; norm_num
  have h3 : poly (89997/100000 : ℝ) < 0 := by unfold poly; norm_num
  have h4 : 0 < poly (89998/100000 : ℝ) := by unfold poly; norm_num
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc'
    (show (53567753/100000000 : ℝ) ≤ 53567754/100000000 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨h2.le,h1.le⟩)
  obtain ⟨b,hb,hf⟩ := intermediate_value_Icc
    (show (89997/100000 : ℝ) ≤ 89998/100000 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨h3.le,h4.le⟩)
  refine ⟨a,b,ha.1.lt_of_ne ?_,ha.2.lt_of_ne ?_,hb.1.lt_of_ne ?_,hb.2.lt_of_ne ?_,he,hf⟩
  · intro h; subst a; exact h1.ne he.symm
  · intro h; subst a; exact h2.ne he
  · intro h; subst b; exact h3.ne hf
  · intro h; subst b; exact h4.ne hf.symm

theorem real_signs :
    ∃ a b : ℝ, 53567753/100000000 < a ∧ a < 53567754/100000000 ∧
      89997/100000 < b ∧ b < 89998/100000 ∧ poly a = 0 ∧ poly b = 0 ∧
      ∀ u : ℝ, 0 < u → u < 1 →
        (u < a → 0 < poly u) ∧ (a < u → u < b → poly u < 0) ∧
        (b < u → 0 < poly u) ∧ (poly u = 0 → u = a ∨ u = b) := by
  obtain ⟨a,b,h1,h2,h3,h4,ha,hb⟩ := real_roots
  refine ⟨a,b,h1,h2,h3,h4,ha,hb,?_⟩
  intro u hu hu'
  exact root_signs a b u ha hb (by linarith) (by linarith)
    (by linarith) (by linarith) hu hu'

#print axioms real_roots
#print axioms real_signs
end
end Cube4Maximum
