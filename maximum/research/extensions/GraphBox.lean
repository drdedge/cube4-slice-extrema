import Fubini3

namespace Cube4Maximum
open MeasureTheory Set

theorem graphAt_nonneg (a b c d s : ℝ) (ha : 0 ≤ a) :
    0 ≤ graphAt a b c d s := by
  unfold graphAt width
  apply div_nonneg _ (by positivity)
  iterate 3
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro _ _
  split <;> norm_num

/-- Domain of the three free coordinates in the rescaled graph chart. -/
def graphBox (a b c d t : ℝ) : Set Triple :=
  {p | |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1 ∧ |t-b*p.1-c*p.2.1-d*p.2.2| ≤ a}

theorem graphBox_measurable (a b c d t : ℝ) : MeasurableSet (graphBox a b c d t) := by
  apply IsClosed.measurableSet
  simp only [graphBox, Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop

theorem graphBox_volume (a b c d t : ℝ) (ha : 0 < a) :
    volume (graphBox a b c d t) = ENNReal.ofReal (8*a*graphAt a b c d t) := by
  rw [volume_triple _ (graphBox_measurable ..) (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩),
      graphAt, mul_div_cancel₀ _ (by positivity : 8*a ≠ 0)]
  apply congrArg ENNReal.ofReal
  apply intervalIntegral.integral_congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro y hy
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx hy hz
  have he : t-b*x-c*y-d*z = -(-t+d*z+c*y+b*x) := by ring
  classical
  simp only [Set.indicator, graphBox, mem_ofPred_eq, true_and, abs_neg, abs_le.mpr hx, abs_le.mpr hy, abs_le.mpr hz, he]

theorem graphBox_integral (a b c d t : ℝ) (ha : 0 < a) :
    (∫ p, (graphBox a b c d t).indicator (fun _ => (1:ℝ)) p) =
      8*a*graphAt a b c d t := by
  change (∫ p, (graphBox a b c d t).indicator (1 : Triple → ℝ) p) = _
  rw [integral_indicator_one (graphBox_measurable ..), Measure.real, graphBox_volume _ _ _ _ _ ha,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (graphAt_nonneg _ _ _ _ _ ha.le))]

end Cube4Maximum
