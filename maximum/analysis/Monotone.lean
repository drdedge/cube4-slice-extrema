import RealBranch
import Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Cube4Maximum
noncomputable section
open Set

theorem branch_endpoint : branchVolume 1 < 120778/100000 := by
  have h : Real.sqrt (3+(1:ℝ)^2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  unfold branchVolume branchS
  rw [h]
  norm_num

theorem branch_direction (u : ℝ) (hu : 0 < u) (h1 : u < 1) :
    (0 < poly u → 0 < deriv branchVolume u) ∧
    (poly u < 0 → deriv branchVolume u < 0) := by
  have hs : 0 < branchS u := by unfold branchS; positivity
  have he : 10000*(branchS u)^2 = 729*(3+u^2) := by
    unfold branchS
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨hp,hn,_⟩ := factor_sign u _ hu h1 hs he
  rw [(branch_deriv u hu).deriv]
  constructor
  · exact fun h => div_pos (mul_pos (sub_pos.mpr h1) (hp.mpr h)) (by positivity)
  · exact fun h => div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr h1) (hn.mpr h)) (by positivity)

theorem branch_shape :
    ∃ a b : ℝ, 53567753/100000000 < a ∧ a < 53567754/100000000 ∧
      89997/100000 < b ∧ b < 89998/100000 ∧ poly a = 0 ∧ poly b = 0 ∧
      StrictMonoOn branchVolume (Ioc 0 a) ∧ StrictAntiOn branchVolume (Icc a b) ∧
      StrictMonoOn branchVolume (Icc b 1) := by
  obtain ⟨a,b,h1,h2,h3,h4,ha,hb,signs⟩ := real_signs
  refine ⟨a,b,h1,h2,h3,h4,ha,hb,?_,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun u hu => (branch_deriv u hu.1).continuousAt.continuousWithinAt
    rw [interior_Ioc]
    rintro u ⟨hu,hua⟩
    have hu1 : u < 1 := by linarith
    exact (branch_direction u hu hu1).1 ((signs u hu hu1).1 hua)
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · rintro u ⟨h,_⟩
      exact (branch_deriv u (by linarith)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    rintro u ⟨hau,hub⟩
    have hu : 0 < u := by linarith
    have hu1 : u < 1 := by linarith
    exact (branch_direction u hu hu1).2 ((signs u hu hu1).2.1 hau hub)
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · rintro u ⟨h,_⟩
      exact (branch_deriv u (by linarith)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    rintro u ⟨hbu,hu1⟩
    have hu : 0 < u := by linarith
    exact (branch_direction u hu hu1).1 ((signs u hu hu1).2.2.1 hbu)

-- A competing value above the exclusion bound must lie on the first two arcs.
theorem branch_comparison :
    ∃ a : ℝ, 53567753/100000000 < a ∧ a < 53567754/100000000 ∧ poly a = 0 ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 → 120778/100000 ≤ branchVolume u →
        u = a ∨ branchVolume u < branchVolume a := by
  obtain ⟨a,b,h1,h2,h3,h4,ha,_,up,down,last⟩ := branch_shape
  refine ⟨a,h1,h2,ha,?_⟩
  intro u hu hu1 hv
  rcases lt_trichotomy u a with hut | hut | hut
  · exact Or.inr (up ⟨hu,hut.le⟩ ⟨by linarith,le_rfl⟩ hut)
  · exact Or.inl hut
  by_cases hub : u ≤ b
  · exact Or.inr (down ⟨le_rfl,by linarith⟩ ⟨hut.le,hub⟩ hut)
  have h := last.monotoneOn ⟨by linarith,hu1⟩ ⟨by linarith,le_rfl⟩ hu1
  exact False.elim ((not_lt_of_ge (hv.trans h)) branch_endpoint)

#print axioms branch_comparison
#print axioms branch_endpoint
#print axioms branch_shape
end
end Cube4Maximum
