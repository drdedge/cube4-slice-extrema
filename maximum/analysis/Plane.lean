import Isometry
import Chart

namespace Cube4Maximum
noncomputable section

def pack : Quad ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun v := (v 0,v 1,v 2,v 3)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

theorem pack_dot (p q : Quad) : ∑ i, pack p i * pack q i = dotQuad p q := by
  rw [Fin.sum_univ_four]
  rfl

theorem chart_dot (x : Fin 4 → ℝ) (p q : Quad) :
    ∑ i, (align x).symm (pack p) i * (align x).symm (pack q) i = dotQuad p q := by
  rw [← align_dot x, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, pack_dot]

def sliceChart (x : Fin 4 → ℝ) (p : Triple) :=
  (align x).symm (pack (chart (mag x 0) (mag x 1) (mag x 2) (mag x 3) p.1 p.2.1 p.2.2))

theorem sliceChart_cube (x : Fin 4 → ℝ) (p : Triple) :
    (∀ i, |sliceChart x p i| ≤ 1/2) ↔
    inCube (chart (mag x 0) (mag x 1) (mag x 2) (mag x 3) p.1 p.2.1 p.2.2) := by
  rw [← align_cube x]
  unfold sliceChart
  rw [LinearEquiv.apply_symm_apply]
  generalize chart _ _ _ _ _ _ _ = q
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem sliceChart_bijective (x : Fin 4 → ℝ) (hx : unitNormal x) :
    Set.BijOn (sliceChart x) Set.univ {y | ∑ i, x i*y i = 27/200} := by
  have ha : 0 < mag x 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := mag_sorted x
    by_contra! h
    have hu := mag_unit x hx
    rw [show mag x 0 = 0 by linarith, show mag x 1 = 0 by linarith,
        show mag x 2 = 0 by linarith, show mag x 3 = 0 by linarith] at hu
    norm_num at hu
  let L := pack.trans (align x).symm
  have he (q : Quad) : ∑ i, x i * L q i =
      mag x 0*q.1 + mag x 1*q.2.1 + mag x 2*q.2.2.1 + mag x 3*q.2.2.2 := by
    rw [← align_dot x, align_normal]
    simp only [L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Fin.sum_univ_four]
    rfl
  have hl : Set.BijOn L (plane (mag x 0) (mag x 1) (mag x 2) (mag x 3))
      {y | ∑ i, x i*y i = 27/200} := by
    refine ⟨fun p hp => (he p).trans hp, L.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨p,rfl⟩ := L.surjective y
    exact ⟨p,(he p).symm.trans hy,rfl⟩
  exact hl.comp (chart_bijective _ _ _ _ ha)

#print axioms chart_dot
#print axioms sliceChart_cube
#print axioms sliceChart_bijective
end
end Cube4Maximum
