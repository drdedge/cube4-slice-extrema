import PairSection
import LateTriple

namespace Cube4Maximum
set_option maxHeartbeats 1000000

theorem handoff_pair (t : ℝ) (hl : 107/100 ≤ t) (hu : t ≤ 129/100) :
    let r := Real.sqrt 2/2
    unitNormal ![r,r,0,0] ∧ volumeAt ![r,r,0,0] t = Real.sqrt 2-t := by
  intro r
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rt : 129/100 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have n : r^2+r^2 = 1 := by unfold r; linarith
  have peak : PairSection.peak t = Real.sqrt 2 := by
    apply min_eq_left
    have h := Real.sq_sqrt (show 0 ≤ t^2-1 by nlinarith)
    have b : 3/2 ≤ t*Real.sqrt 2 := by
      nlinarith [show 141/100 < Real.sqrt 2 by nlinarith]
    nlinarith [Real.sqrt_nonneg (t^2-1)]
  refine ⟨by simpa [unitNormal,Fin.sum_univ_four] using n,?_⟩
  have eq := (PairSection.high le_rfl (show 0 ≤ r by unfold r; positivity) n
    (by linarith : 1 < t) (by linarith)).2.2.2.mpr (by rw [peak]; unfold r; ring)
  rw [eq,peak,PairSection.tail,sq]
  ring

/-- The triple first overtakes the equal pair at the larger root of a quadratic. -/
theorem handoff_cross :
    ∃ s ∈ Set.Ioo (12835760494/10000000000 : ℝ) (12835760495/10000000000),
      ∀ t ∈ Set.Icc (107/100 : ℝ) (129/100),
        (3*Real.sqrt 3*(Real.sqrt 3-t)^2/8 ≤ Real.sqrt 2-t ↔ t ≤ s) ∧
        (Real.sqrt 2-t ≤ 3*Real.sqrt 3*(Real.sqrt 3-t)^2/8 ↔ s ≤ t) := by
  let f (t : ℝ) := 3*Real.sqrt 3*(3+t^2)/8-5*t/4-Real.sqrt 2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have roots : 141421356237309/100000000000000 < Real.sqrt 2 ∧
      Real.sqrt 2 < 141421356237310/100000000000000 ∧
      173205080756887/100000000000000 < Real.sqrt 3 ∧
      Real.sqrt 3 < 173205080756888/100000000000000 := by
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [Real.sqrt_nonneg 3,Real.sqrt_nonneg 2,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨a,b,c,d⟩ := roots
  have l : f (12835760494/10000000000) < 0 := by unfold f; linarith
  have u : 0 < f (12835760495/10000000000) := by unfold f; linarith
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨s,⟨hs,he⟩,z⟩ := intermediate_value_Icc
    (by norm_num : (12835760494:ℝ)/10000000000 ≤ 12835760495/10000000000)
    cont.continuousOn (show (0:ℝ) ∈ _ from ⟨l.le,u.le⟩)
  refine ⟨s,⟨hs.lt_of_ne (by rintro rfl; linarith),he.lt_of_ne (by rintro rfl; linarith)⟩,?_⟩
  rintro t ⟨ht,_⟩
  have p : 0 < 3*Real.sqrt 3*(s+t)/8-5/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr c.le) (show 0 ≤ s+t by linarith)]
  have id : 3*Real.sqrt 3*(Real.sqrt 3-t)^2/8-(Real.sqrt 2-t) =
      (t-s)*(3*Real.sqrt 3*(s+t)/8-5/4) := by
    unfold f at z
    linear_combination z + (3*Real.sqrt 3/8-3*t/4)*sq
  constructor <;> constructor <;> intro h <;> nlinarith only [id,h,p]

#print axioms handoff_pair
#print axioms handoff_cross
end Cube4Maximum
