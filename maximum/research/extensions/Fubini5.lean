import Five
import GraphBox
import Pack3

namespace Cube4Maximum
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1000000

def params5 (a b c d e t : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | (∀ i, |p i| ≤ 1) ∧ |t-b*p 0-c*p 1-d*p 2-e*p 3| ≤ a}

private theorem split_volume (s : Set (ℝ × Triple)) :
    volume ((fun p : ℝ × Triple => (WithLp.toLp 2 ![p.2.1,p.2.2.1,p.2.2.2,p.1] :
      EuclideanSpace ℝ (Fin 4))) '' s) = volume s := by
  let f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))
  have hf : MeasurePreserving f :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinTwo (fun _ => ℝ))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  let g := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).trans
    ((MeasurableEquiv.refl ℝ).prodCongr f)
  have hg : MeasurePreserving g :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod hf).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3)
  have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  rw [← hg.measure_preimage_equiv s, ← h.measure_preimage_equiv]
  congr 1
  ext v
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  intro hv
  refine ⟨(v 3,v 0,v 1,v 2),hv,?_⟩
  ext i
  fin_cases i <;> rfl

/-- Integrate the three-coordinate fibres in the remaining free coordinate. -/
theorem volume_params5 (a b c d e t : ℝ) (ha : 0 < a) :
    volume (params5 a b c d e t) = ENNReal.ofReal (16*a*section5 a b c d e t) := by
  let S : Set (ℝ × Triple) := {p | |p.1| ≤ 1 ∧ p.2 ∈ graphBox a b c d (t-e*p.1)}
  have eq : params5 a b c d e t = (fun p : ℝ × Triple =>
      (WithLp.toLp 2 ![p.2.1,p.2.2.1,p.2.2.2,p.1] : EuclideanSpace ℝ (Fin 4))) '' S := by
    ext v
    constructor
    · rintro ⟨h,hv⟩
      refine ⟨(v 3,v 0,v 1,v 2),⟨h 3,h 0,h 1,h 2,?_⟩,?_⟩
      · convert hv using 2
        dsimp
        ring
      · ext i
        fin_cases i <;> rfl
    · rintro ⟨⟨w,x,y,z⟩,⟨hw,hx,hy,hz,h⟩,rfl⟩
      refine ⟨?_,?_⟩
      · intro i
        fin_cases i
        · exact hx
        · exact hy
        · exact hz
        · exact hw
      · change |t-b*x-c*y-d*z-e*w| ≤ a
        rw [show t-b*x-c*y-d*z-e*w=t-e*w-b*x-c*y-d*z by ring]
        exact h
  have hs : MeasurableSet S := by
    apply IsClosed.measurableSet
    change IsClosed {p : ℝ × Triple | |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2.1| ≤ 1 ∧
      |p.2.2.2| ≤ 1 ∧ |t-e*p.1-b*p.2.1-c*p.2.2.1-d*p.2.2.2| ≤ a}
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop
  have sub : S ⊆ Icc ((-1,-1,-1,-1) : ℝ × Triple) (1,1,1,1) := by
    rintro p ⟨hw,hx,hy,hz,_⟩
    obtain ⟨w₀,w₁⟩ := abs_le.mp hw
    obtain ⟨x₀,x₁⟩ := abs_le.mp hx
    obtain ⟨y₀,y₁⟩ := abs_le.mp hy
    obtain ⟨z₀,z₁⟩ := abs_le.mp hz
    exact ⟨⟨w₀,x₀,y₀,z₀⟩,w₁,x₁,y₁,z₁⟩
  have fin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono sub)
    isCompact_Icc.measure_lt_top).ne
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Integrable f (volume.prod volume) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const fin)
  have he : volume S = ENNReal.ofReal (∫ p, f p ∂volume.prod volume) := by
    rw [show (∫ p, f p ∂volume.prod volume) = volume.real S from
      integral_indicator_one (μ := volume) hs, Measure.real, ENNReal.ofReal_toReal fin]
  rw [eq,split_volume,he,integral_prod _ hf]
  apply congrArg ENNReal.ofReal
  have hide (w : ℝ) (hw : w ∉ Icc (-1:ℝ) 1) : (∫ p, f (w,p)) = 0 := by
    have h (p : Triple) : f (w,p) = 0 :=
      indicator_of_notMem (fun (k : (w,p) ∈ S) => hw (abs_le.mp k.1)) _
    simp [h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hide,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),section5,
    show ∀ q : ℝ, 16*a*(q/2)=8*a*q from fun q => by ring, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro w hw
  rw [uIcc_of_le (by norm_num)] at hw
  have h : |w| ≤ 1 := abs_le.mpr hw
  dsimp only
  rw [← graphBox_integral a b c d (t-e*w) ha]
  apply integral_congr_ae
  filter_upwards with p
  classical
  simp only [f,S,indicator,mem_ofPred_eq,h,true_and]

#print axioms volume_params5
end
end Cube4Maximum
