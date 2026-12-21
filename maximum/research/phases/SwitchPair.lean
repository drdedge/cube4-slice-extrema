import SwitchCandidates
import Pair
import FloorMin

namespace Cube4Maximum.Switch
open MeasureTheory Floor
set_option maxHeartbeats 1500000

noncomputable section
def two : Vector4 := ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]
def three : Vector4 := ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,0]
def four : Vector4 := ![1/2,1/2,1/2,1/2]
end

theorem pair_value (t : ℝ) (ht : 2*(Real.sqrt 2-1) < t) (hu : t ≤ 11/10) :
    unitNormal two ∧ slabAt two t = pair t := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have low : 11/10 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have n : (Real.sqrt 2/2)^2+(Real.sqrt 2/2)^2+(0:ℝ)^2+0^2=1 := by linarith
  refine ⟨by simpa [unitNormal,two,Fin.sum_univ_four] using n,?_⟩
  rw [two,slab_chamber _ _ _ _ _ le_rfl (by positivity) le_rfl le_rfl n
    (by positivity) (by linarith) (by linarith)]
  rw [show 4*(Real.sqrt 2/2)*(Real.sqrt 2/2) = 2 by linarith]
  unfold pair
  linarith

theorem diag_value (t : ℝ) (ht : 101/100 ≤ t) (hu : t ≤ 11/10) :
    unitNormal four ∧ slabAt four t = diag t := by
  have n : unitNormal four := by norm_num [four,unitNormal,Fin.sum_univ_four]
  have e : slabAt four t = slab (1/2) (1/2) (1/2) (1/2) t := by
    apply intervalIntegral.integral_congr
    intro z _
    rw [volumeAt_graph four z n,mag_of_sorted four (by norm_num [four])
      (by norm_num [four]) (by norm_num [four]) (by norm_num [four])]
    rfl
  refine ⟨n,?_⟩
  rw [e]
  have h := cap_formula (1/2) (1/2) (1/2) (1/2) t le_rfl le_rfl le_rfl (by norm_num)
    (by linarith) (by linarith) (by linarith)
  unfold cap at h
  norm_num at h
  unfold diag
  linarith only [h]

theorem pair_lower (a b t : ℝ) (ab : b ≤ a) (hb : 0 ≤ b) (n : a^2+b^2=1)
    (ht : 2*(Real.sqrt 2-1) < t) (hu : t ≤ 11/10) :
    pair t ≤ slabAt ![a,b,0,0] t ∧ (slabAt ![a,b,0,0] t = pair t → a=b) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have low : 11/10 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have tp : 0 < t := by linarith
  rcases lt_or_ge t 1 with h|h
  · have e := Pair.envelope a b t ab hb n tp h
    dsimp only at e
    have l : Real.sqrt 2*t-t^2/2 < t := by nlinarith [mul_pos tp (sub_pos.mpr ht)]
    rw [min_eq_right l.le] at e
    exact ⟨e.1,fun q => (((e.2.2.1.mp q).resolve_left (fun z => l.not_ge z.2))).1⟩
  have hn : a^2+b^2+(0:ℝ)^2+0^2=1 := by simpa using n
  have ha := hb.trans ab
  rcases le_or_gt (a+b) t with sat|act
  · have sum : ∑ i, |(![a,b,0,0] : Vector4) i| ≤ t := by
      simpa [Fin.sum_univ_four,abs_of_nonneg ha,abs_of_nonneg hb] using sat
    have full := (slab_full _ _).mpr sum
    rw [volume_slab4 _ _ (by simpa [unitNormal,Fin.sum_univ_four] using hn) tp.le] at full
    have z : pair t < slabAt ![a,b,0,0] t := by
      have lt : pair t < 1 := by unfold pair; nlinarith [sq_pos_of_pos (show 0 < Real.sqrt 2-t by linarith)]
      apply lt_of_not_ge
      intro g
      have w := ENNReal.ofReal_le_ofReal g
      rw [full] at w
      exact (show ENNReal.ofReal (pair t) < 1 by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr lt).not_ge w
    exact ⟨z.le, fun q => (z.ne' q).elim⟩
  rcases ab.eq_or_lt with e|e
  · have v : a = Real.sqrt 2/2 := by rw [e] at n; nlinarith
    rw [e,v]
    exact ⟨(pair_value t ht hu).2.ge, fun _ => rfl⟩
  have bp : 0 < b := by nlinarith
  have ap := bp.trans e
  have ord : a+b < Real.sqrt 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr e)]
  have gt : 0 < (a+b-t)*(Real.sqrt 2*t-1)+(Real.sqrt 2-t)*((a+b)*t-1) :=
    add_pos (mul_pos (by linarith) (by nlinarith)) (mul_pos (by linarith) (by nlinarith))
  have strict : pair t < slabAt ![a,b,0,0] t := by
    rw [slab_chamber _ _ _ _ _ ab hb le_rfl le_rfl hn bp (by nlinarith) (by linarith)]
    unfold pair
    rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
    linear_combination mul_pos (sub_pos.mpr ord) gt + (2-2*Real.sqrt 2*t+t^2)*n +
      (2*t*(a+b)-1-t^2)*sq
  exact ⟨strict.le, fun q => (strict.ne' q).elim⟩

#print axioms pair_lower
#print axioms pair_value
#print axioms diag_value
end Cube4Maximum.Switch
