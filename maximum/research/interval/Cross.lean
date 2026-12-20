import Gap
import GapLow
import Peak
namespace Cube4Maximum.IntervalA
open Filter Topology Set
set_option maxHeartbeats 1000000

private theorem cross_aux
    (low : ∀ u ∈ Icc (1/2:ℝ) (63/100), branchVolume (129/500) u < branchVolume (129/500) 1) :
    ∃ t : ℝ, 129/500 < t ∧ t < 27/100 ∧
      (∃ u ∈ Icc (1/2:ℝ) (63/100), branchVolume t u = branchVolume t 1) ∧
      (∀ u ∈ Icc (1/2:ℝ) (63/100), branchVolume t u ≤ branchVolume t 1) := by
  let K := Icc (1/2:ℝ) (63/100)
  let L := {t : ℝ | ∀ u ∈ K, branchVolume t u < branchVolume t 1}
  let R := {t : ℝ | ∃ u ∈ K, branchVolume t 1 < branchVolume t u}
  have lop : IsOpen L := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ∀ᶠ s in 𝓝 t, ∀ u ∈ K, branchVolume s u < branchVolume s 1
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    apply ContinuousAt.eventually_lt
    · unfold branchVolume branchS
      fun_prop (disch := positivity)
    · unfold branchVolume branchS
      fun_prop (disch := positivity)
    exact ht u hu
  have rop : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨u,hu,h⟩
    have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hs : ∀ᶠ s in 𝓝 t, branchVolume s 1 < branchVolume s u := by
      apply ContinuousAt.eventually_lt
      · unfold branchVolume branchS
        fun_prop (disch := positivity)
      · unfold branchVolume branchS
        fun_prop (disch := positivity)
      exact h
    exact hs.mono (fun _ he => ⟨u,hu,he⟩)
  have high : 27/100 ∈ R := by
    refine ⟨443/828,by norm_num [K],?_⟩
    exact Cube4Maximum.branch_endpoint.trans Cube4Maximum.branch_witness
  have miss : ¬ Icc (129/500:ℝ) (27/100) ⊆ L ∪ R := by
    intro sub
    obtain ⟨t,_,l,u,hu,r⟩ := isPreconnected_Icc L R lop rop sub
      ⟨129/500,by norm_num,low⟩ ⟨27/100,by norm_num,high⟩
    exact (l u hu).not_ge r.le
  obtain ⟨t,ht,hn⟩ := not_subset.mp miss
  have l : t ∉ L := fun h => hn (Or.inl h)
  have r : t ∉ R := fun h => hn (Or.inr h)
  have le : ∀ u ∈ K, branchVolume t u ≤ branchVolume t 1 :=
    fun u hu => le_of_not_gt (fun h => r ⟨u,hu,h⟩)
  refine ⟨t,ht.1.lt_of_ne (fun h => l (h ▸ low)),ht.2.lt_of_ne (fun h => r (h.symm ▸ high)),?_,le⟩
  change ¬ ∀ u ∈ K, branchVolume t u < branchVolume t 1 at l
  push Not at l
  obtain ⟨u,hu,h⟩ := l
  exact ⟨u,hu,(le u hu).antisymm h⟩

-- The first value at which the best member of the restricted symmetric
-- family ties the diagonal. This compares the two formulae only.
theorem diagonal_cross :
    ∃ t : ℝ, 129/500 < t ∧ t < 27/100 ∧
      (∃ u ∈ Icc (1/2:ℝ) (63/100), branchVolume t u = branchVolume t 1) ∧
      (∀ u ∈ Icc (1/2:ℝ) (63/100), branchVolume t u ≤ branchVolume t 1) ∧
      (∀ s ∈ Icc (129/500:ℝ) (139/500), s < t →
        ∀ u ∈ Icc (1/2:ℝ) (63/100), branchVolume s u < branchVolume s 1) ∧
      (∀ s ∈ Icc (129/500:ℝ) (139/500), t < s →
        ∃ u ∈ Icc (1/2:ℝ) (63/100), branchVolume s 1 < branchVolume s u) := by
  obtain ⟨t,hl,hh,⟨u,hu,he⟩,bound⟩ := cross_aux gap_low
  have ht : t ∈ Icc (129/500:ℝ) (139/500) := ⟨hl.le,by linarith⟩
  refine ⟨t,hl,hh,⟨u,hu,he⟩,bound,?_,?_⟩
  · intro s hs hst v hv
    have h := gap_mono v hv hs ht hst
    dsimp only at h
    linarith only [h,bound v hv]
  · intro s hs hts
    refine ⟨u,hu,?_⟩
    have h := gap_mono u hu ht hs hts
    dsimp only at h
    linarith only [h,he]

#print axioms diagonal_cross
end Cube4Maximum.IntervalA
