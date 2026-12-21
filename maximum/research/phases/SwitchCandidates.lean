import SwitchCross
import LateTriple
import SlabVolume
import Phase4

namespace Cube4Maximum.Switch
open MeasureTheory intervalIntegral
set_option maxHeartbeats 1200000

theorem triple_value (t : ℝ) (lo : 101/100 ≤ t) (hi : t ≤ 11/10) :
    slabAt ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,0] t = triple t := by
  let x : Vector4 := ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,0]
  have h : t ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hx : unitNormal x := (late_triple t (by linarith) h).1
  have supp : ∑ i, |x i| ≤ Real.sqrt 3 := by
    simp [Fin.sum_univ_four,x,abs_of_nonneg (show (0:ℝ) ≤ Real.sqrt 3/3 by positivity)]
    linarith
  have full := (slab_full _ _).mpr supp
  rw [volume_slab4 _ _ hx (Real.sqrt_nonneg _)] at full
  have total : slabAt x (Real.sqrt 3) = 1 := by
    have p : 0 < slabAt x (Real.sqrt 3) := ENNReal.ofReal_pos.mp (by rw [full]; norm_num)
    exact (ENNReal.ofReal_eq_ofReal_iff p.le zero_le_one).mp (by rw [full,ENNReal.ofReal_one])
  have part := volumeAt_intervalIntegrable x hx (show 0 ≤ t by linarith)
  have all := volumeAt_intervalIntegrable x hx (Real.sqrt_nonneg 3)
  have split := integral_add_adjacent_intervals part (part.symm.trans all)
  have tail : (∫ z in t..Real.sqrt 3, volumeAt x z) = Real.sqrt 3*(Real.sqrt 3-t)^3/8 := by
    have eq : (∫ z in t..Real.sqrt 3, volumeAt x z) =
        ∫ z in t..Real.sqrt 3, 3*Real.sqrt 3*(Real.sqrt 3-z)^2/8 := by
      apply integral_congr
      rw [Set.uIcc_of_le h]
      exact fun z hz => (late_triple z (by linarith [hz.1]) hz.2).2
    rw [eq,integral_eq_sub_of_hasDerivAt (f := fun z => -Real.sqrt 3*(Real.sqrt 3-z)^3/8)]
    · ring
    · intro z _
      convert ((((hasDerivAt_id' z).const_sub (Real.sqrt 3)).pow 3).const_mul
        (-Real.sqrt 3)).div_const 8 using 1
      ring
    · exact (by fun_prop : Continuous (fun z : ℝ => 3*Real.sqrt 3*(Real.sqrt 3-z)^2/8)).intervalIntegrable _ _
  rw [tail] at split
  change slabAt x t + _ = slabAt x (Real.sqrt 3) at split
  change slabAt x t = _
  unfold triple
  linarith only [total,split]

theorem triple_attained (t : ℝ) (lo : 101/100 ≤ t) (hi : t ≤ 11/10) :
    volume (slabSet ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,0] t) = ENNReal.ofReal (triple t) := by
  have h : t ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [volume_slab4 _ _ (late_triple t (by linarith) h).1 (by linarith),triple_value t lo hi]

#print axioms triple_value
#print axioms triple_attained
end Cube4Maximum.Switch
