import Rotate
import Hausdorff

namespace Cube4Maximum
open MeasureTheory Set
noncomputable section
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
variable {n : ℕ}

private def splitNormal (R : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) :
    E (n+1) ≃ᵐ ℝ × E n :=
  R.symm.toMeasurableEquiv.trans <|
    (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).trans <|
        (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ))

private theorem split_preserving (R : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) :
    MeasurePreserving (splitNormal R) := by
  have h : MeasurePreserving R.symm.toMeasurableEquiv := R.symm.measurePreserving
  have g := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  exact (((MeasurePreserving.id (volume : Measure ℝ)).prod (g.symm _)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) |>.comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1)))).comp h

private theorem fibre_iso (R : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (s : ℝ) :
    Isometry (fun y : E n => (splitNormal R).symm (s,y)) := by
  apply R.isometry.comp
    (f := fun y : E n => WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n+1) => ℝ) 0).symm (s,y.ofLp)))
  apply Isometry.of_dist_eq
  intro y z
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  simp [MeasurableEquiv.piFinSuccAbove]

private theorem slab_finite (x : Fin (n+1) → ℝ) (t : ℝ) :
    volume (slabSet x t) ≠ ⊤ := by
  have sub : slabSet x t ⊆ Metric.closedBall 0 (Real.sqrt (∑ _ : Fin (n+1), (1/2 : ℝ)^2)) := by
    intro y hy
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [PiLp.zero_apply, dist_zero_right, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy.1 i) _
  exact (lt_of_le_of_lt (measure_mono sub) (isCompact_closedBall _ _).measure_lt_top).ne

private theorem fold_even (f g : ℝ → ℝ) (hf : Integrable f) (he : ∀ s, f (-s) = f s)
    (t : ℝ) (ht : 0 ≤ t) (hout : ∀ s, ¬ |s| ≤ t/2 → f s = 0)
    (hin : ∀ s ∈ Icc 0 (t/2), f s = g (2*s)) :
    (∫ s, f s) = ∫ s in (0:ℝ)..t, g s := by
  have ht' : 0 ≤ t/2 := by positivity
  have eq : (∫ s in -(t/2)..0, f s) = ∫ s in (0:ℝ)..t/2, f s := by
    simpa only [neg_zero,he] using (intervalIntegral.integral_comp_neg
      (a := 0) (b := t/2) f).symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (-(t/2)) (t/2)) (fun s hs => hout s (fun h => hs (abs_le.mp h))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -(t/2) ≤ t/2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (b := 0) hf.intervalIntegrable hf.intervalIntegrable, eq, ← two_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t/2) g 2
  rw [smul_eq_mul, mul_zero, show 2*(t/2)=t by ring] at h
  rw [← h]
  congr 1
  exact intervalIntegral.integral_congr (by rw [uIcc_of_le ht']; exact hin)

set_option maxHeartbeats 500000 in
/-- Integrate parallel sections, with offset parameter twice the signed distance. -/
theorem slab_coarea (x : Fin (n+1) → ℝ) (t : ℝ) (hx : ∑ i, x i ^ 2 = 1) (ht : 0 ≤ t) :
    volume (slabSet x t) = ENNReal.ofReal (∫ s in (0:ℝ)..t, (μHE[n] (sectionSet x s)).toReal) := by
  obtain ⟨R,hR⟩ := rotation x hx
  let e := splitNormal R
  have he (v : E (n+1)) : (e v).1 = ∑ i, x i * v i := by
    change (R.symm v) 0 = _
    simpa using (hR (R.symm v)).symm
  let S := e.symm ⁻¹' slabSet x t
  have hs : MeasurableSet S := by
    apply e.symm.measurable
    unfold slabSet
    simp only [ofPred_and, ofPred_forall]
    apply MeasurableSet.inter
    · apply MeasurableSet.iInter
      intro i
      exact measurableSet_le (by fun_prop) (by fun_prop)
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hvol : volume S = volume (slabSet x t) :=
    ((split_preserving R).symm _).measure_preimage_equiv _
  have fin : volume S ≠ ⊤ := hvol.symm ▸ slab_finite x t
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Integrable f (volume.prod volume) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const fin)
  let F := fun s : ℝ => ∫ y : E n, f (s,y)
  have inner (s : ℝ) (h : |s| ≤ t/2) : F s = (μHE[n] (sectionSet x (2*s))).toReal := by
    let P : Set (E n) := (fun y => (s,y)) ⁻¹' S
    have hp : MeasurableSet P := (measurable_const.prodMk measurable_id) hs
    have him : sectionSet x (2*s) = (fun y => e.symm (s,y)) '' P := by
      ext v
      constructor
      · rintro ⟨hv,hxv⟩
        have h0 : (e v).1 = s := by rw [he, hxv]; ring
        have hv' : e.symm (s,(e v).2) = v := by rw [← h0]; simp
        refine ⟨(e v).2, ?_, hv'⟩
        change e.symm (s,(e v).2) ∈ slabSet x t
        rw [hv']
        exact ⟨hv, by rwa [← he, h0]⟩
      rintro ⟨y,hy,rfl⟩
      exact ⟨hy.1, by rw [← he, e.apply_symm_apply]; dsimp; ring⟩
    rw [him, (fibre_iso R s).euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    have hfibre : (fun y => f (s,y)) = P.indicator (fun _ => (1:ℝ)) := by
      funext y
      by_cases h : y ∈ P
      · rw [indicator_of_mem h]; exact indicator_of_mem (show (s,y) ∈ S from h) (fun _ => (1:ℝ))
      · rw [indicator_of_notMem h]; exact indicator_of_notMem (show (s,y) ∉ S from h) (fun _ => (1:ℝ))
    unfold F
    rw [hfibre]
    exact integral_indicator_one (μ := volume) hp
  have outside (s : ℝ) (h : ¬ |s| ≤ t/2) : F s = 0 := by
    have hz (y : E n) : f (s,y) = 0 := by
      apply indicator_of_notMem
      intro hy
      apply h
      have hy' := hy.2
      rwa [← he,e.apply_symm_apply] at hy'
    simp [F,hz]
  have even (s : ℝ) : F (-s) = F s := by
    by_cases h : |s| ≤ t/2
    · rw [inner s h, inner (-s) (by rwa [abs_neg]), mul_neg, section_even]
    rw [outside s h, outside (-s) (by rwa [abs_neg])]
  have eq : (∫ p, f p ∂volume.prod volume) = (volume S).toReal :=
    integral_indicator_one (μ := volume) hs
  rw [← hvol, ← ENNReal.ofReal_toReal fin, ← eq, integral_prod _ hf]
  exact congrArg ENNReal.ofReal (fold_even F _ hf.integral_prod_left even t ht outside
    (fun s hs => inner s (by rw [abs_of_nonneg hs.1]; exact hs.2)))

#print axioms slab_coarea
end
end Cube4Maximum
