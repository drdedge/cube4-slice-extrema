import Coarea

namespace Cube4Maximum
open MeasureTheory Set
variable {n : ℕ}
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
private def box (n : ℕ) : Set (Space n) := {y | ∀ i, |y i| ≤ 1/2}

private theorem box_volume : volume (box n) = 1 := by
  let s := Icc (fun _ : Fin (n+1) => (-1/2:ℝ)) (fun _ => (1/2:ℝ))
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))
  have e : box n = (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm ⁻¹' s := by
    ext y
    change (∀ i, |y i| ≤ 1/2) ↔ (∀ i, -1/2 ≤ y i) ∧ ∀ i, y i ≤ 1/2
    simp only [abs_le,forall_and,neg_div]
  rw [e,h.measure_preimage_equiv]
  unfold s
  rw [Real.volume_Icc_pi]
  norm_num

variable (x : Fin (n+1) → ℝ) (t : ℝ)

private theorem support_bound (y : Space n) (hy : y ∈ box n) :
    |∑ i, x i * y i| ≤ (∑ i, |x i|)/2 := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

theorem section_empty (h : ∑ i, |x i| < t) : sectionSet x t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  have b := support_bound x y hy.1
  rw [hy.2] at b
  linarith [le_abs_self (t/2)]

theorem slab_unit_le : volume (slabSet x t) ≤ 1 := by
  rw [← box_volume (n := n)]
  exact measure_mono fun _ h => h.1

/-- A strict support violation cuts out an open neighbourhood inside the cube. -/
private theorem missed (h : t < ∑ i, |x i|) :
    0 < volume (box n \ slabSet x t) := by
  let U : Set (Space n) := {y | (∀ i, |y i| < 1/2) ∧ t/2 < ∑ i, x i*y i}
  have ho : IsOpen U := by
    unfold U
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_const (by fun_prop))
  refine lt_of_lt_of_le (ho.measure_pos volume ?_) (measure_mono ?_)
  · let f := fun r : ℝ => r * ∑ i, |x i|
    have c : Continuous f := by unfold f; fun_prop
    have p : (1/2:ℝ) ∈ {r | t/2 < f r} := by change t/2 < f (1/2); unfold f; linarith
    obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const c) _ p
    obtain ⟨r,hr,hr'⟩ := exists_between (show max 0 (1/2-ε) < 1/2 by
      rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨rp,rb⟩ := max_lt_iff.mp hr
    have fr : t/2 < f r := hball (show r ∈ Metric.ball (1/2:ℝ) ε by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
    let y : Space n := WithLp.toLp 2 (fun i => if x i < 0 then -r else r)
    refine ⟨y,fun i => ?_,?_⟩
    · simp [y,apply_ite abs, abs_of_pos rp,-one_div,hr']
    · convert fr using 1
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [y]
      split
      · rw [abs_of_neg (by assumption)]; ring
      · rw [abs_of_nonneg (by linarith)]; ring
  · intro y hy
    exact ⟨fun i => (hy.1 i).le, fun hs => hy.2.not_ge ((le_abs_self _).trans hs.2)⟩

theorem slab_full : volume (slabSet x t) = 1 ↔ ∑ i, |x i| ≤ t := by
  constructor
  · intro eq
    by_contra! h
    have hs : MeasurableSet (slabSet x t) := by
      unfold slabSet
      rw [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).measurableSet.inter
        (isClosed_le (by fun_prop) continuous_const).measurableSet
    have m := missed x t h
    rw [measure_sdiff (μ := volume) (show slabSet x t ⊆ box n from fun _ h => h.1) hs.nullMeasurableSet (by simp [eq]), box_volume, eq,
        tsub_self] at m
    exact lt_irrefl _ m
  · intro h
    have e : slabSet x t = box n := by
      exact Subset.antisymm (fun _ hy => hy.1)
        (fun y hy => ⟨hy,(support_bound x y hy).trans (by linarith)⟩)
    rw [e,box_volume]

theorem slab_max_high (t : ℝ) (ht : 1 ≤ t) :
    (∃ x : Vector4, unitNormal x ∧ volume (slabSet x t) = 1) ∧
    ∀ x : Vector4, unitNormal x → volume (slabSet x t) ≤ 1 ∧
      (volume (slabSet x t) = 1 ↔ ∑ i, |x i| ≤ t) := by
  refine ⟨⟨![1,0,0,0], ?_, (slab_full _ _).mpr ?_⟩,
    fun y _ => ⟨slab_unit_le y t,slab_full y t⟩⟩
  · simp [unitNormal,Fin.sum_univ_succ]
  · simpa [Fin.sum_univ_succ] using ht

theorem section_min_high (t : ℝ) (ht : 1 < t) :
    ∃ x : Vector4, unitNormal x ∧ μHE[3] (sectionSet x t) = 0 := by
  refine ⟨![1,0,0,0], by simp [unitNormal,Fin.sum_univ_succ], ?_⟩
  rw [section_empty _ _ (by simpa [Fin.sum_univ_succ] using ht), measure_empty]

/-- At the circumscribed sphere every direction ties for both objectives. -/
theorem end_four (v : Vector4) (hv : unitNormal v) :
    volume (slabSet v 2) = 1 ∧ μHE[3] (sectionSet v 2) = 0 := by
  unfold unitNormal at hv
  constructor
  · apply (slab_full _ _).mpr
    have h (i : Fin 4) : |v i| ≤ (v i)^2 + 1/4 := by
      nlinarith [sq_nonneg (|v i| - 1/2),sq_abs (v i)]
    have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [Finset.sum_add_distrib,hv] at b
    norm_num at b
    exact b
  · let p : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => v i)
    have sub : sectionSet v 2 ⊆ {p} := by
      intro y hy
      have e : ∑ i, y i ^ 2 ≤ 1 := by
        have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          pow_le_pow_left₀ (abs_nonneg _) (hy.1 i) 2
        norm_num [sq_abs] at b
        exact b
      have z : ∑ i, (y i - v i)^2 ≤ 0 := by
        simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum, show ∀ i, 2*y i*v i = 2*(v i*y i) by intro; ring, hv,hy.2]
        linarith
      change y = p
      ext i
      have h := Finset.single_le_sum (f := fun j => (y j - v j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((h.trans z).antisymm (sq_nonneg _)))
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 4))
      (show 0 < ((3 : ℕ) : ℝ) by norm_num)
    exact measure_mono_null sub (by simp only [Measure.euclideanHausdorffMeasure_def,
      smul_apply, measure_singleton, smul_zero])

#print axioms slab_max_high
#print axioms section_min_high
#print axioms end_four
#print axioms slab_full
#print axioms section_empty
end Cube4Maximum
