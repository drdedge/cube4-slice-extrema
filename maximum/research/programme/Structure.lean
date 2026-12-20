import Phase4

namespace Cube4Maximum
open MeasureTheory

/-- Every offset above one admits a strictly decreasing, full-support unit
normal whose whole cube lies strictly between the bounding planes. -/
theorem geometric_normal (n : ℕ) {t : ℝ} (ht : 1 < t) :
    ∃ x : Fin (n+1) → ℝ, (∑ i, x i ^ 2 = 1) ∧ (∀ i, 0 < x i) ∧
      StrictAnti x ∧ ∑ i, |x i| < t := by
  have tp : 0 < t := by linarith
  let q := (t-1)/t
  have qp : 0 < q := div_pos (by linarith) tp
  have ql : q < 1 := (div_lt_iff₀ tp).mpr (by linarith)
  let v (i : Fin (n+1)) := q ^ (i : ℕ)
  let r := Real.sqrt (∑ i, v i ^ 2)
  have hr : 1 ≤ r := by
    apply Real.one_le_sqrt.mpr
    simpa [v] using Finset.single_le_sum (f := fun i => v i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (n+1)))
  have rp : 0 < r := by linarith
  have vp (i) : 0 < v i := pow_pos qp _
  refine ⟨fun i => v i / r, ?_, fun i => div_pos (vp i) rp, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div]
    exact (div_eq_one_iff_eq (by positivity)).mpr
      (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).symm
  · intro i j ij
    exact div_lt_div_of_pos_right (pow_right_strictAnti₀ qp ql (show i.val < j.val from ij)) rp
  · simp only [abs_of_pos (div_pos (vp _) rp), ← Finset.sum_div]
    apply (div_lt_iff₀ rp).mpr
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right tp.le hr)
    unfold v
    rw [Fin.sum_univ_eq_sum_range (fun i => q^i), geom_sum_eq ql.ne,
      div_lt_iff_of_neg (sub_neg.mpr ql)]
    have h : t*(q-1) = -1 := by unfold q; field_simp; ring
    rw [h]
    linarith [pow_pos qp (n+1)]

/-- Even among full-support normals, no dimension-independent bound on
the number of levels holds for *all* global extremisers. -/
theorem distinct_extremiser (n : ℕ) {t : ℝ} (ht : 1 < t) :
    ∃ x : Fin (n+1) → ℝ, (∑ i, x i ^ 2 = 1) ∧ (∀ i, 0 < x i) ∧
      StrictAnti x ∧ μHE[n] (sectionSet x t) = 0 ∧ volume (slabSet x t) = 1 ∧
      ∀ y : Fin (n+1) → ℝ, μHE[n] (sectionSet x t) ≤ μHE[n] (sectionSet y t) ∧
        volume (slabSet y t) ≤ volume (slabSet x t) := by
  obtain ⟨x,hx,hp,hs,hl⟩ := geometric_normal n ht
  refine ⟨x,hx,hp,hs,?_⟩
  rw [section_empty x t hl, measure_empty, (slab_full x t).mpr hl.le]
  exact ⟨rfl,rfl,fun y => ⟨bot_le,slab_unit_le y t⟩⟩

/-- The positive stationary equations in a single-cap chamber permit at
most two coefficient values. The common multiplier need not be known. -/
theorem reciprocal_two_levels {ι : Type*} {x : ι → ℝ} {k m : ℝ}
    (pos : ∀ i, 0 < x i) (eq : ∀ i, k - 1 / x i = m * x i)
    {i j : ι} (ne : x i ≠ x j) (l : ι) : x l = x i ∨ x l = x j := by
  have pair (u v : ι) (h : x u ≠ x v) : m * x u * x v = 1 := by
    have e := sub_eq_sub_iff_add_eq_add.mpr
      (show k - 1 / x u + m * x v = m * x u + (k - 1 / x v) by rw [eq u,eq v])
    have hu := pos u
    have hv := pos v
    have s : (x u-x v)*(m*x u*x v-1) = 0 := by
      field_simp at e
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_left (sub_ne_zero.mpr h))
  by_cases h : x l = x i
  · exact .inl h
  right
  have a := pair i j ne
  exact mul_left_cancel₀ (left_ne_zero_of_mul (a ▸ one_ne_zero : m*x i*x j ≠ 0))
    ((pair i l (Ne.symm h)).trans a.symm)

/-- In the open one-vertex chamber the same equations actually force one
level if the exponent is at least four. This applies to both cap powers. -/
theorem reciprocal_constant {ι : Type*} {x : ι → ℝ} {s p m : ℝ}
    (hp : 4 ≤ p) (hs : 0 < s) (wall : ∀ i, s < 2*x i)
    (eq : ∀ i, p/s - 1 / x i = m * x i) (i j : ι) : x i = x j := by
  have u := wall i
  have v := wall j
  have hi : 0 < x i := by linarith
  have hj : 0 < x j := by linarith
  have e : p*(x i*x j) = s*(x i+x j) ∨ x i = x j := by
    have a := eq i
    have b := eq j
    field_simp at a b
    have h : (p*(x i*x j) - s*(x i+x j))*(x i-x j) = 0 := by
      linear_combination (x i)^2 * b - (x j)^2 * a
    simpa only [mul_eq_zero,sub_eq_zero] using h
  exact e.resolve_left (by nlinarith [mul_lt_mul_of_pos_right u hj,
    mul_lt_mul_of_pos_right v hi, mul_le_mul_of_nonneg_right hp (mul_pos hi hj).le])

#print axioms reciprocal_constant
#print axioms distinct_extremiser
#print axioms reciprocal_two_levels
end Cube4Maximum
