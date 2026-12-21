import NearAxis
import HandoffFinal
import Hausdorff

namespace Cube4Maximum
open PairSection MeasureTheory Set
set_option maxHeartbeats 1600000

/-- The optimal pair becomes equal at 3/(2√2). -/
theorem peak_equal_iff (t : ℝ) (ht : 1 < t) (hu : t ≤ 129/100) :
    peak t = Real.sqrt 2 ↔ 3/(2*Real.sqrt 2) ≤ t := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ht' : t < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have r := Real.sq_sqrt (show 0 ≤ t^2-1 by nlinarith)
  rw [peak,min_eq_left_iff,div_le_iff₀ (by positivity)]
  constructor
  · intro h
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr ht'.le) (Real.sqrt_nonneg (t^2-1)) |>.mpr
      (show Real.sqrt 2-t ≤ Real.sqrt (t^2-1) by linarith)]
  · intro h
    nlinarith [Real.sqrt_nonneg (t^2-1)]

private theorem equal_pair (x : Vector4) (hx : unitNormal x) :
    (mag x 2 = 0 ∧ mag x 3 = 0 ∧ mag x 0+mag x 1 = Real.sqrt 2) ↔
      orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0] := by
  rw [orbit_sorted_iff _ _ _ _ _ le_rfl (by positivity) le_rfl le_rfl]
  constructor
  · rintro ⟨c,d,h⟩
    have n := mag_unit x hx
    rw [c,d] at n
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [← h] at sq
    have e : mag x 0 = mag x 1 := by nlinarith
    exact ⟨by linarith,by linarith,c,d⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨c,d,by linarith⟩

noncomputable def outerValue (s t : ℝ) :=
  if t ≤ s then tail (peak t) t else 3*Real.sqrt 3*(Real.sqrt 3-t)^2/8

def outerWinner (s t : ℝ) (x : Vector4) : Prop :=
  (t ≤ s ∧ mag x 2 = 0 ∧ mag x 3 = 0 ∧ mag x 0+mag x 1 = peak t) ∨
  (s ≤ t ∧ orbit x ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,0])

private theorem outer_real :
    ∃ s ∈ Ioo (12835760494/10000000000 : ℝ) (12835760495/10000000000),
      ∀ t ∈ Ioc (1 : ℝ) (129/100),
        (∃ y : Vector4, unitNormal y ∧ volumeAt y t = outerValue s t) ∧
        ∀ x : Vector4, unitNormal x →
          volumeAt x t ≤ outerValue s t ∧
          (volumeAt x t = outerValue s t ↔ outerWinner s t x) := by
  obtain ⟨s,hs,cross⟩ := handoff_cross
  refine ⟨s,hs,?_⟩
  rintro t ⟨ht,hu⟩
  rcases le_total t (107/100) with h|h
  · have lt : t < s := by linarith [hs.1]
    simpa only [outerValue,outerWinner,lt.le,lt.not_ge,ite_true,true_and,false_and,or_false]
      using near_axis_max t ht h
  have eq := (peak_equal_iff t ht hu).mpr (by
    rw [div_le_iff₀ (by positivity)]
    have low : 141/100 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    nlinarith)
  obtain ⟨a,b⟩ := cross t ⟨h,hu⟩
  have val : outerValue s t = max (Real.sqrt 2-t) (3*Real.sqrt 3*(Real.sqrt 3-t)^2/8) := by
    unfold outerValue
    split
    · rename_i l
      rw [eq,tail,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),max_eq_left (a.mpr l)]
      ring
    · rename_i l
      exact (max_eq_right (b.mpr (le_of_not_ge l))).symm
  rw [val]
  obtain ⟨att,bound⟩ := handoff_max t h hu
  refine ⟨att,fun x hx => ?_⟩
  rw [outerWinner,eq,equal_pair x hx,← a,← b]
  exact bound x hx

/-- Sharp Euclidean section measure after the axial face, through the
pair/triple tie and up to the previously verified late interval. -/
theorem hausdorff_outer_max :
    ∃ s ∈ Ioo (12835760494/10000000000 : ℝ) (12835760495/10000000000),
      ∀ t ∈ Ioc (1 : ℝ) (129/100),
        let M := ENNReal.ofReal (outerValue s t)
        (∃ y : Vector4, unitNormal y ∧ μHE[3] (cubeSection y t) = M) ∧
        ∀ x : Vector4, unitNormal x →
          μHE[3] (cubeSection x t) ≤ M ∧
          (μHE[3] (cubeSection x t) = M ↔ outerWinner s t x) := by
  obtain ⟨s,hs,h⟩ := outer_real
  refine ⟨s,hs,?_⟩
  intro t ht
  obtain ⟨⟨y,hy,e⟩,bound⟩ := h t ht
  have pos : 0 ≤ outerValue s t := e ▸ volumeAt_nonneg y t
  refine ⟨⟨y,hy,by rw [hausdorff_section _ _ hy,e]⟩,fun x hx => ?_⟩
  rw [hausdorff_section _ _ hx]
  exact ⟨ENNReal.ofReal_le_ofReal (bound x hx).1,
    (ENNReal.ofReal_eq_ofReal_iff (volumeAt_nonneg x _) pos).trans (bound x hx).2⟩

#print axioms peak_equal_iff
#print axioms hausdorff_outer_max
end Cube4Maximum
