import TripleSection
import Geometry
import Formula

namespace Cube4Maximum
set_option maxHeartbeats 1000000

theorem triple_cap (t : ℝ) (l : Real.sqrt 3/3 ≤ t) (u : t ≤ Real.sqrt 3) :
    let r := Real.sqrt 3/3
    unitNormal ![r,r,r,0] ∧
      volumeAt ![r,r,r,0] t = 3*Real.sqrt 3*(Real.sqrt 3-t)^2/8 := by
  intro r
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have rp : 0 < r := by unfold r; positivity
  have hi : r ≤ t := l
  have n : unitNormal ![r,r,r,0] := by
    simp [unitNormal,Fin.sum_univ_four,r]
    linarith
  refine ⟨n,?_⟩
  rw [volumeAt_graph _ _ n, mag_of_sorted ![r,r,r,0] le_rfl le_rfl rp.le le_rfl]
  change graphAt r r r 0 t = _
  rw [TripleSection.formula _ _ _ _ rp rp rp]
  have lo : 0 ≤ r+r+r-t := by unfold r; linarith
  rw [show ramp 2 (r+r+r-t) = (Real.sqrt 3-t)^2 by
    rw [ramp,max_eq_left lo]; unfold r; ring]
  have zero (z : ℝ) (hz : z ≤ 0) : ramp 2 z = 0 := by simp [ramp,max_eq_right hz]
  repeat rw [zero _ (by linarith)]
  have g : 3*Real.sqrt 3*r^3 = 1 := by
    unfold r
    linear_combination (Real.sqrt 3^2+3)/9 * sq
  field_simp
  linear_combination -(Real.sqrt 3-t)^2*g

theorem late_triple (t : ℝ) (l : 1 ≤ t) (u : t ≤ Real.sqrt 3) :
    let r := Real.sqrt 3/3
    unitNormal ![r,r,r,0] ∧
      volumeAt ![r,r,r,0] t = 3*Real.sqrt 3*(Real.sqrt 3-t)^2/8 :=
  triple_cap t (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) u

noncomputable def lateGap (t : ℝ) := 3*Real.sqrt 3*(Real.sqrt 3-t)^2/8 - (2-t)^3/3

private theorem late_decreasing : StrictAntiOn lateGap (Set.Icc (129/100) (7/5)) := by
  intro x hx y hy h
  let a := 7/5-x
  let b := 7/5-y
  have ha : 0 ≤ a := sub_nonneg.mpr hx.2
  have hb : 0 ≤ b := sub_nonneg.mpr hy.2
  have aa : a ≤ 11/100 := by unfold a; linarith [hx.1]
  have bb : b ≤ 11/100 := by unfold b; linarith [hy.1]
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have bound : (17:ℝ)/10 < Real.sqrt 3 ∧ Real.sqrt 3 < 174/100 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 3]
  have p : 0 < 3*Real.sqrt 3/8*(2*Real.sqrt 3-14/5+a+b)-9/25-
      3/5*(a+b)-(a^2+a*b+b^2)/3 := by
    nlinarith [bound.2,mul_le_mul aa aa ha (by norm_num),mul_le_mul aa bb hb (by norm_num),
      mul_le_mul bb bb hb (by norm_num),mul_nonneg (sub_nonneg.mpr bound.1.le) (add_nonneg ha hb)]
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr h) p using 1
  unfold lateGap a b
  ring

open Subdivision in
theorem late_diag (t : ℝ) (l : 1 ≤ t) (u : t < 2) :
    unitNormal ![1/2,1/2,1/2,1/2] ∧ volumeAt ![1/2,1/2,1/2,1/2] t = (2-t)^3/3 := by
  have n : unitNormal ![1/2,1/2,1/2,1/2] := by norm_num [unitNormal,Fin.sum_univ_four]
  refine ⟨n,?_⟩
  rw [volumeAt_graph _ _ n,mag_of_sorted ![1/2,1/2,1/2,1/2] le_rfl le_rfl le_rfl (by norm_num)]
  change graphAt (1/2) (1/2) (1/2) (1/2) t = _
  have e := graph_total (1/2) (1/2) (1/2) (1/2) t (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [allSigns,total,cuts,term,wall,liftI,row] at e
  simp (disch := linarith) only [ite_eq_right,add_zero] at e
  rw [ite_eq_left u.le] at e
  split_ifs at e with h
  · have ht : t = 1 := by linarith
    subst t
    norm_num at e ⊢
    linarith
  apply mul_left_cancel₀ (show t ≠ 0 by linarith)
  linarith only [e]


theorem late_cross : ∃ s ∈ Set.Ioo (139/100 : ℝ) (7/5), ∀ t ∈ Set.Icc (129/100 : ℝ) (7/5),
    (0 < lateGap t ↔ t < s) ∧ (lateGap t = 0 ↔ t = s) ∧ (lateGap t < 0 ↔ s < t) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have cube := congrArg (fun z : ℝ => z * Real.sqrt 3) sq
  change Real.sqrt 3 ^ 2 * Real.sqrt 3 = 3 * Real.sqrt 3 at cube
  have bound : (173205:ℝ)/100000 < Real.sqrt 3 ∧ Real.sqrt 3 < 173206/100000 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 3]
  have l : 0 < lateGap (139/100) := by unfold lateGap; linarith [bound.1]
  have u : lateGap (7/5) < 0 := by unfold lateGap; linarith [bound.2]
  have cont : Continuous lateGap := by unfold lateGap; fun_prop
  obtain ⟨s,⟨hs,he⟩,z⟩ := intermediate_value_Icc' (by norm_num : (139:ℝ)/100 ≤ 7/5)
    cont.continuousOn (show (0:ℝ) ∈ _ from ⟨u.le,l.le⟩)
  have i : s ∈ Set.Icc (129/100 : ℝ) (7/5) := ⟨by linarith,he⟩
  refine ⟨s,⟨hs.lt_of_ne (by rintro rfl; linarith),he.lt_of_ne (by rintro rfl; linarith)⟩,?_⟩
  intro t ht
  rw [← z]
  exact ⟨⟨fun h => lt_of_not_ge fun g => h.not_ge (late_decreasing.antitoneOn i ht g),
    late_decreasing ht i⟩, late_decreasing.injOn.eq_iff ht i,
    ⟨fun h => lt_of_not_ge fun g => h.not_ge (late_decreasing.antitoneOn ht i g),
    late_decreasing i ht⟩⟩

#print axioms late_triple
#print axioms late_diag
#print axioms late_cross
end Cube4Maximum
