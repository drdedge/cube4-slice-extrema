import Peak
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

namespace Cube4Maximum
noncomputable section

def orderAbs (x : Fin 4 → ℝ) : Equiv.Perm (Fin 4) := Tuple.sort (fun i => -|x i|)

def mag (x : Fin 4 → ℝ) (i : Fin 4) := |x (orderAbs x i)|

def unitNormal (x : Fin 4 → ℝ) := ∑ i, x i ^ 2 = 1

theorem mag_sorted (x : Fin 4 → ℝ) :
    mag x 1 ≤ mag x 0 ∧ mag x 2 ≤ mag x 1 ∧ mag x 3 ≤ mag x 2 ∧ 0 ≤ mag x 3 := by
  have hm : Antitone (mag x) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -|x k|) hij)
  exact ⟨hm (by decide), hm (by decide), hm (by decide), abs_nonneg _⟩

theorem mag_unit (x : Fin 4 → ℝ) (h : unitNormal x) :
    mag x 0 ^ 2 + mag x 1 ^ 2 + mag x 2 ^ 2 + mag x 3 ^ 2 = 1 := by
  have he : ∑ i, mag x i ^ 2 = 1 := by
    simp only [mag, sq_abs]
    exact (Equiv.sum_comp (orderAbs x) (fun i => x i ^ 2)).trans h
  simpa [Fin.sum_univ_succ, add_assoc] using he

theorem mag_of_sorted (x : Fin 4 → ℝ) (h1 : x 1 ≤ x 0) (h2 : x 2 ≤ x 1)
    (h3 : x 3 ≤ x 2) (h4 : 0 ≤ x 3) : mag x = x := by
  have hn (i : Fin 4) : 0 ≤ x i := by fin_cases i <;> simp <;> linarith
  have hp : orderAbs x = Equiv.refl _ := by
    unfold orderAbs
    apply Tuple.sort_eq_refl_iff_monotone.mpr
    simp only [abs_of_nonneg (hn _)]
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith
  funext i
  simp [mag, hp, abs_of_nonneg (hn i)]

#print axioms mag_sorted
#print axioms mag_unit
#print axioms mag_of_sorted
end
end Cube4Maximum
