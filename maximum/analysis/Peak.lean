import Monotone
namespace Cube4Maximum
noncomputable section

theorem branch_witness : 120778/100000 < branchVolume (443/828) := by
  have h : Real.sqrt (3+(443/828:ℝ)^2) = 1501/828 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  unfold branchVolume branchS
  rw [h]
  norm_num

theorem branch_peak :
    ∃ u : ℝ, 53567753/100000000 < u ∧ u < 53567754/100000000 ∧
      poly u = 0 ∧ 120778/100000 < branchVolume u ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 → v ≠ u → branchVolume v < branchVolume u := by
  obtain ⟨u,h1,h2,hp,hmax⟩ := branch_comparison
  have hw := branch_witness
  have hu : 120778/100000 < branchVolume u := by
    rcases hmax (443/828) (by norm_num) (by norm_num) hw.le with he | hl
    · rwa [← he]
    exact hw.trans hl
  refine ⟨u,h1,h2,hp,hu,?_⟩
  intro v hv hv1 hne
  by_cases h : 120778/100000 ≤ branchVolume v
  · exact (hmax v hv hv1 h).resolve_left hne
  exact (lt_of_not_ge h).trans hu

theorem peak_normal (u : ℝ) (h1 : 53567753/100000000 < u)
    (h2 : u < 53567754/100000000) :
    ∃ a d : ℝ, 0 < d ∧ d < a ∧ a^2+a^2+a^2+d^2 = 1 ∧
      a+a-a-d < 27/100 ∧ 27/100 < -a+a+a+d ∧
      chamber a a a d (27/100) = 48*a*a*a*d*branchVolume u := by
  let r := Real.sqrt (3+u^2)
  have hu : 0 < u := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have lo : 173/100 < r := by nlinarith [sq_nonneg u]
  have hi : r < 2 := by nlinarith
  refine ⟨1/r,u/r,by positivity,(div_lt_div_iff_of_pos_right hr).mpr (by linarith),?_,?_,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    linarith
  · field_simp
    linarith
  · unfold chamber branchVolume branchS
    change _ = 48*(1/r)*(1/r)*(1/r)*(u/r)*
      (r*((3+u-27/100*r)^3-(3-u-27/100*r)^3-3*(1+u-27/100*r)^3)/(48*u))
    field_simp
    ring

#print axioms branch_peak
#print axioms peak_normal
end
end Cube4Maximum
