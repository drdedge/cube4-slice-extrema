import Plane
import Volume
namespace Cube4Maximum
noncomputable section

abbrev Vector4 := Fin 4 → ℝ

/- Euclidean three-volume of the centred unit cube cut by x · y = 27/200.
The chart uses the largest absolute coefficient as pivot. Its three
columns have the same Gram matrix after undoing the signed permutation. -/
open scoped Classical in
def sliceVolume (x : Vector4) : ℝ :=
  chartJac (mag x 0) (mag x 1) (mag x 2) (mag x 3) *
    (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, ∫ w in (-1:ℝ)..1,
      if ∀ i, |sliceChart x (w,y,z) i| ≤ 1/2 then (1:ℝ) else 0)

theorem aligned_volume (x : Vector4) :
    sliceVolume x = chartVolume (mag x 0) (mag x 1) (mag x 2) (mag x 3) := by
  classical
  unfold sliceVolume chartVolume
  apply congrArg (fun t : ℝ => chartJac (mag x 0) (mag x 1) (mag x 2) (mag x 3) * t)
  apply intervalIntegral.integral_congr
  intro z _
  apply intervalIntegral.integral_congr
  intro y _
  apply intervalIntegral.integral_congr
  intro w _
  exact if_congr (sliceChart_cube x (w,y,z)) rfl rfl

def orbit (x y : Vector4) : Prop :=
  ∃ p : Equiv.Perm (Fin 4), ∀ i, |x i| = |y (p i)|

theorem orbit_iff (x y : Vector4) : orbit x y ↔ mag x = mag y := by
  refine ⟨?_,same_orbit x y⟩
  rintro ⟨p,h⟩
  let f := fun i => -|y i|
  have e : (fun i => -|x i|) = f ∘ p := funext fun i => congrArg Neg.neg (h i)
  have hs := Tuple.comp_perm_comp_sort_eq_comp_sort (f := f) (σ := p)
  funext i
  unfold mag orderAbs
  rw [e,h]
  exact neg_injective (congrFun hs i)

def optimalNormal (u : ℝ) : Vector4 :=
  fun i => if i = 3 then u*(1/Real.sqrt (3+u^2)) else 1/Real.sqrt (3+u^2)

private theorem identify (u a b c d : ℝ) (hab : a = b) (hbc : b = c)
    (ha : a = 1/Real.sqrt (3+u^2)) (hd : d = u*a)
    (v : Vector4) (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) (h3 : v 3 = d) :
    v = optimalNormal u := by
  rw [← hab,ha] at h1
  rw [← hbc,← hab,ha] at h2
  rw [hd,ha] at h3
  rw [ha] at h0
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem global_maximum :
    ∃ u : ℝ, 53567753/100000000 < u ∧ u < 53567754/100000000 ∧ poly u = 0 ∧
      unitNormal (optimalNormal u) ∧ sliceVolume (optimalNormal u) = branchVolume u ∧
      ∀ x : Vector4, unitNormal x → sliceVolume x ≤ branchVolume u ∧
        (sliceVolume x = branchVolume u ↔ orbit x (optimalNormal u)) := by
  obtain ⟨u,h1,h2,hp,⟨a,d,hd,hda,n,eq⟩,hm⟩ := ordered_volume
  obtain ⟨_,_,ha,he⟩ := (hm a a a d le_rfl le_rfl hda.le hd.le n).2 eq
  let v : Vector4 := fun i => if i = 3 then d else a
  have ev : v = optimalNormal u :=
    identify u a a a d rfl rfl ha he v rfl rfl rfl rfl
  have hv : unitNormal v := by
    unfold unitNormal
    simpa [v, Fin.sum_univ_succ,add_assoc] using n
  have mv : mag v = v := mag_of_sorted v le_rfl le_rfl hda.le hd.le
  refine ⟨u,h1,h2,hp,ev ▸ hv,?_,?_⟩
  · rw [← ev,aligned_volume,mv]
    exact eq
  intro x hx
  obtain ⟨h01,h12,h23,h3⟩ := mag_sorted x
  obtain ⟨bound,unique⟩ := hm _ _ _ _ h01 h12 h23 h3 (mag_unit x hx)
  rw [aligned_volume,orbit_iff,← ev,mv]
  refine ⟨bound,?_,?_⟩
  · intro h
    obtain ⟨ab,bc,aa,dd⟩ := unique h
    exact (identify u _ _ _ _ ab bc aa dd (mag x) rfl rfl rfl rfl).trans ev.symm
  · intro h
    rw [h]
    exact eq

#print axioms global_maximum
end
end Cube4Maximum
