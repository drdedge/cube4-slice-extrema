import Order

namespace Cube4Maximum
noncomputable section

private def flipSign (v : ℝ) := if 0 ≤ v then (1:ℝ) else -1

private theorem flip_twice (v t : ℝ) : flipSign v * (flipSign v * t) = t := by
  unfold flipSign
  split <;> simp

/-- Put the normal in decreasing absolute order by an orthogonal signed permutation. -/
def align (x : Fin 4 → ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun y i := flipSign (x (orderAbs x i)) * y (orderAbs x i)
  invFun y i := flipSign (x i) * y ((orderAbs x).symm i)
  left_inv y := by funext i; simp [flip_twice]
  right_inv y := by funext i; simp [flip_twice]
  map_add' y z := by funext i; simp [mul_add]
  map_smul' r y := by funext i; simp [mul_left_comm]

theorem align_normal (x : Fin 4 → ℝ) : align x x = mag x := by
  funext i
  change flipSign (x (orderAbs x i)) * x (orderAbs x i) = |x (orderAbs x i)|
  unfold flipSign
  split
  · rename_i h
    simp [abs_of_nonneg h]
  · rename_i h
    simp [abs_of_neg (lt_of_not_ge h)]

theorem align_dot (x y z : Fin 4 → ℝ) :
    ∑ i, align x y i * align x z i = ∑ i, y i * z i := by
  rw [← Equiv.sum_comp (orderAbs x) (fun i => y i * z i)]
  apply Finset.sum_congr rfl
  intro i _
  change flipSign (x (orderAbs x i)) * y (orderAbs x i) *
    (flipSign (x (orderAbs x i)) * z (orderAbs x i)) = _
  unfold flipSign
  split <;> simp

theorem align_cube (x y : Fin 4 → ℝ) :
    (∀ i, |align x y i| ≤ 1/2) ↔ ∀ i, |y i| ≤ 1/2 := by
  have h (i : Fin 4) : |align x y i| = |y (orderAbs x i)| := by
    change |flipSign (x (orderAbs x i)) * y (orderAbs x i)| = _
    unfold flipSign
    split <;> simp
  simp only [h]
  exact ((orderAbs x).surjective.forall (p := fun i => |y i| ≤ 1/2)).symm

theorem align_slice (x : Fin 4 → ℝ) :
    Set.BijOn (align x)
      {y | (∀ i, |y i| ≤ 1/2) ∧ ∑ i, x i * y i = 27/200}
      {y | (∀ i, |y i| ≤ 1/2) ∧ ∑ i, mag x i * y i = 27/200} := by
  have e (y : Fin 4 → ℝ) : ∑ i, mag x i * align x y i = ∑ i, x i * y i := by
    rw [← align_normal x, align_dot]
  refine ⟨fun y hy => ⟨(align_cube x y).mpr hy.1, (e y).trans hy.2⟩,
    (align x).injective.injOn, ?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := (align x).surjective y
  exact ⟨z, ⟨(align_cube x z).mp hy.1, (e z).symm.trans hy.2⟩, rfl⟩

theorem same_orbit (x y : Fin 4 → ℝ) (h : mag x = mag y) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i, |x i| = |y (p i)| := by
  refine ⟨(orderAbs x).symm.trans (orderAbs y), fun i => ?_⟩
  simpa only [mag, Equiv.apply_symm_apply, Equiv.trans_apply] using
    congrFun h ((orderAbs x).symm i)

#print axioms align_slice
#print axioms same_orbit
end
end Cube4Maximum
