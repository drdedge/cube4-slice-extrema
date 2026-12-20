import Rotate
import Mathlib.Data.Fin.Tuple.Sort

namespace Cube4Maximum
open MeasureTheory
noncomputable section
variable {n : ℕ}

private def permAbs (x : Fin n → ℝ) := Tuple.sort (fun i => -|x i|)
def sortedMag (x : Fin n → ℝ) (i : Fin n) := |x (permAbs x i)|

theorem sorted5 (x : Fin 5 → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
    let m := sortedMag x
    m 1 ≤ m 0 ∧ m 2 ≤ m 1 ∧ m 3 ≤ m 2 ∧ m 4 ≤ m 3 ∧ 0 ≤ m 4 ∧
    m 0^2+m 1^2+m 2^2+m 3^2+m 4^2=1 := by
  have hm : Antitone (sortedMag x) := fun _ _ hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -|x i|) hij)
  refine ⟨hm (by decide), hm (by decide), hm (by decide), hm (by decide), abs_nonneg _, ?_⟩
  have h : ∑ i, sortedMag x i ^ 2 = 1 := by
    simp only [sortedMag, sq_abs]
    exact (Equiv.sum_comp (permAbs x) (fun i => x i ^ 2)).trans hx
  simpa [Fin.sum_univ_succ, add_assoc] using h

theorem tuple5 (m : Fin 5 → ℝ) :
    m = ![m 0,m 1,m 2,m 3,m 4] := by
  funext i
  fin_cases i <;> rfl

theorem pivot5 (x : Fin 5 → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
    0 < sortedMag x 0 := by
  obtain ⟨ab,bc,cd,de,e,n⟩ := sorted5 x hx
  by_contra! h
  have z (i : Fin 5) : sortedMag x i = 0 := by
    fin_cases i <;> simp <;> linarith
  simp [z] at n

/-- A signed permutation acts simultaneously on the normal and the test point.
The predicate can select either a level set or an interval of levels. -/
private theorem sorted_measure (x : Fin n → ℝ) (P : ℝ → Prop) (k : ℕ) :
    let S := fun u : Fin n → ℝ =>
      {y : EuclideanSpace ℝ (Fin n) | (∀ i, |y i| ≤ 1/2) ∧ P (∑ i, u i * y i)}
    μHE[k] (S x) = μHE[k] (S (sortedMag x)) := by
  intro S
  let p := permAbs x
  let sign := fun i => if x (p i) < 0 then (-1 : ℝ) else 1
  let f := fun y : EuclideanSpace ℝ (Fin n) =>
    (WithLp.toLp 2 (fun i => sign i * y (p i)) : EuclideanSpace ℝ (Fin n))
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro y z
    rw [dist_eq_norm_sub, dist_eq_norm_sub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Eq.trans ?_ (Equiv.sum_comp p (fun i => (y i - z i)^2))
    apply Finset.sum_congr rfl
    intro i _
    change (sign i * y (p i) - sign i * z (p i))^2 = _
    unfold sign
    split <;> ring
  have surj : Function.Surjective f := by
    intro z
    refine ⟨WithLp.toLp 2 (fun i => sign (p.symm i) * z (p.symm i)), ?_⟩
    ext i
    change sign i * (sign (p.symm (p i)) * z (p.symm (p i))) = z i
    rw [p.symm_apply_apply]
    unfold sign
    split <;> ring
  have himage : f '' S x = S (sortedMag x) := by
    ext z
    obtain ⟨y,rfl⟩ := surj z
    have mem : f y ∈ f '' S x ↔ y ∈ S x :=
      ⟨fun ⟨_,h,e⟩ => iso.injective e ▸ h, fun h => ⟨y,h,rfl⟩⟩
    rw [mem]
    have cube (i) : |f y i| = |y (p i)| := by
      change |sign i * y (p i)| = _
      unfold sign
      split <;> simp
    have dot : ∑ i, sortedMag x i * f y i = ∑ i, x i * y i := by
      refine Eq.trans ?_ (Equiv.sum_comp p (fun i => x i * y i))
      apply Finset.sum_congr rfl
      intro i _
      change |x (p i)| * (sign i * y (p i)) = _
      unfold sign
      split
      · rw [abs_of_neg (by assumption)]
        ring
      · rw [abs_of_nonneg (le_of_not_gt (by assumption))]
        ring
    simp only [S, Set.mem_ofPred_eq, dot, cube]
    exact and_congr (show (∀ i, |y i| ≤ 1/2) ↔ ∀ i, |y (p i)| ≤ 1/2 from
      ⟨fun h i => h (p i), fun h i => by simpa using h (p.symm i)⟩) Iff.rfl
  rw [← himage, iso.euclideanHausdorffMeasure_image]

theorem sorted_section (x : Fin (n+1) → ℝ) (t : ℝ) :
    μHE[n] (sectionSet x t) = μHE[n] (sectionSet (sortedMag x) t) :=
  sorted_measure x (· = t/2) n

theorem sorted_slab (x : Fin (n+1) → ℝ) (t : ℝ) :
    volume (slabSet x t) = volume (slabSet (sortedMag x) t) := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact sorted_measure x (fun s => |s| ≤ t/2) _

end
end Cube4Maximum
