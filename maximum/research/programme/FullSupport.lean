import Section5
import FiveFormula
import Sort5

namespace Cube4Maximum
open MeasureTheory

private theorem bound4 (a b c d : ℝ) (ha : 0 < a) (ab : b ≤ a) (bc : c ≤ b)
    (cd : d ≤ c) (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) :
    section5 a b c d 0 (27/100) < 121/100 := by
  obtain ⟨u,lo,hi,_,_,max4⟩ := ordered_volume
  have val : section5 a b c d 0 (27/100) = chartVolume a b c d := by
    simp [section5,graphAt_fixed,chart_graph a b c d ha hn]
    ring
  rw [val]
  apply lt_of_le_of_lt (max4 a b c d ab bc cd hd hn).1
  let r := Real.sqrt (3+u^2)
  have hu : 0 < u := by linarith
  have hr : 0 < r := by unfold r; positivity
  have sq : r^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have l : 181299/100000 < r := by nlinarith
  have h : r < 181300/100000 := by nlinarith
  have ub : (3+u-branchS u)^3 ≤ (304618/100000:ℝ)^3 := by
    unfold branchS
    gcongr <;> change 181299/100000 < Real.sqrt (3+u^2) at l <;> linarith
  have lb : (197481/100000:ℝ)^3 ≤ (3-u-branchS u)^3 := by
    unfold branchS
    gcongr; unfold r at h; linarith
  have lb' : (104616/100000:ℝ)^3 ≤ (1+u-branchS u)^3 := by
    unfold branchS
    gcongr; unfold r at h; linarith
  unfold branchVolume
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show
    (3+u-branchS u)^3-(3-u-branchS u)^3-3*(1+u-branchS u)^3 ≤ 1714/100
    by linarith) hr.le)
  unfold r at h
  linarith

set_option maxHeartbeats 1500000 in
/-- The explicit rational direction beats every lower-dimensional section. -/
theorem full_support (x : Fin 5 → ℝ) (hx : ∑ i, x i ^ 2 = 1)
    (best : ∀ y : Fin 5 → ℝ, ∑ i, y i ^ 2 = 1 →
      μHE[4] (sectionSet y (27/100)) ≤ μHE[4] (sectionSet x (27/100))) :
    ∀ i, x i ≠ 0 := by
  intro i hz
  obtain ⟨ab,bc,cd,de,e,n⟩ := sorted5 x hx
  let m := sortedMag x
  let p := Tuple.sort (fun j => -|x j|)
  have zero : m (p.symm i) = 0 := by
    change |x (p (p.symm i))| = 0
    simp [hz]
  have z : m 4 = 0 := by
    generalize p.symm i = j at zero
    unfold m at *
    fin_cases j <;> simp at zero <;> linarith
  have ha := pivot5 x hx
  have cmp := best ![6/13,6/13,6/13,6/13,5/13] (by norm_num [Fin.sum_univ_succ])
  rw [sorted_section x, tuple5 (sortedMag x), hausdorff5 _ _ _ _ _ _ ha n,
    hausdorff5 _ _ _ _ _ _ (by norm_num) (by norm_num), show sortedMag x 4 = 0 from z] at cmp
  have hn : m 0^2+m 1^2+m 2^2+m 3^2 = 1 := by
    change m 0^2+m 1^2+m 2^2+m 3^2+m 4^2 = 1 at n
    simpa [z] using n
  have lo := bound4 _ _ _ _ ha ab bc cd (e.trans de) hn
  have hi : (121:ℝ)/100 < section5 (6/13) (6/13) (6/13) (6/13) (5/13) (27/100) := by
    rw [section5_formula _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num [signed5,diffRamp,ramp,max_def]
  exact (not_lt_of_ge cmp) ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 <
    section5 (6/13) (6/13) (6/13) (6/13) (5/13) (27/100))).mpr (lo.trans hi))

#print axioms full_support
end Cube4Maximum
