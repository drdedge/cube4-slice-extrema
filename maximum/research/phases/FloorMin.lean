import Floor
import FloorRaw

namespace Cube4Maximum
open MeasureTheory Floor
set_option maxHeartbeats 1200000

private theorem cap_formula (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (ht : a+b ≤ t) (h : t < a+b+c+d) (h₀ : a+b+c-d ≤ t) :
    192*(1-slab a b c d t) = cap a b c d t := by
  have E := raw a b c d t ab bc cd hd ht h
  rw [ramp,max_eq_right (by linarith),zero_pow (by decide : 4 ≠ 0), sub_zero] at E
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  unfold cap
  rw [eq_div_iff (by positivity)]
  linarith only [E]

private theorem minimum_on_support (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 ≤ d) (n : a^2+b^2+c^2+d^2=1) (ht : 5/3 ≤ t) (h : t < a+b+c+d) :
    1-(2-t)^4/12 ≤ slab a b c d t ∧
      (slab a b c d t = 1-(2-t)^4/12 ↔ a=1/2 ∧ b=1/2 ∧ c=1/2 ∧ d=1/2) := by
  rcases le_or_gt (a+b+c-d) t with low|other
  · have pos : 0 < d := by linarith
    have F := cap_formula a b c d t ab bc cd pos (by nlinarith [sq_nonneg (a-b)]) h low
    obtain ⟨L,E⟩ := best a b c d t ab bc cd pos n ht h low
    refine ⟨by linarith only [L,F],fun h' => E (by linarith only [F,h']),?_⟩
    rintro ⟨rfl,rfl,rfl,rfl⟩
    have val : cap (1/2) (1/2) (1/2) (1/2) t = 16*(2-t)^4 := by unfold cap; ring
    linarith only [F,val]
  · have l := two_strict a b c d t ab bc cd hd n ht (by linarith)
    refine ⟨l.le,iff_of_false l.ne' ?_⟩
    rintro ⟨rfl,rfl,rfl,rfl⟩
    linarith

theorem floor_slab_min (x : Vector4) (t : ℝ) (hx : unitNormal x)
    (ht : 5/3 ≤ t) (hu : t < 2) :
    ENNReal.ofReal (1-(2-t)^4/12) ≤ volume (slabSet x t) ∧
      (volume (slabSet x t) = ENNReal.ofReal (1-(2-t)^4/12) ↔
        orbit x ![1/2,1/2,1/2,1/2]) := by
  have low : 0 ≤ 1-(2-t)^4/12 := by
    have h : (2-t)^4 ≤ 1^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  obtain ⟨ab,bc,cd,hd⟩ := mag_sorted x
  rw [orbit_sorted_iff x (1/2) (1/2) (1/2) (1/2) le_rfl le_rfl le_rfl (by norm_num)]
  rcases le_or_gt (mag x 0 + mag x 1 + mag x 2 + mag x 3) t with h|h
  · have s : ∑ i, |x i| ≤ t := by
      rw [← Equiv.sum_comp (orderAbs x) (fun i => |x i|), Fin.sum_univ_four]
      exact h
    rw [(slab_full _ _).mpr s]
    have l : ENNReal.ofReal (1-(2-t)^4/12) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (sub_lt_self _ (div_pos (pow_pos (by linarith) _) (by norm_num)))
    refine ⟨l.le,iff_of_false l.ne' ?_⟩
    rintro ⟨a,b,c,d⟩
    linarith
  rw [volume_slab4 x t hx (by linarith)]
  apply ofReal_min_iff low
  have e : slabAt x t = slab (mag x 0) (mag x 1) (mag x 2) (mag x 3) t :=
    intervalIntegral.integral_congr (fun z _ => volumeAt_graph x z hx)
  rw [e]
  exact minimum_on_support _ _ _ _ _ ab bc cd hd (mag_unit x hx) ht h

theorem floor_slab_attained (t : ℝ) (ht : 5/3 ≤ t) (hu : t < 2) :
    ∃ x : Vector4, unitNormal x ∧ volume (slabSet x t) = ENNReal.ofReal (1-(2-t)^4/12) := by
  let x : Vector4 := ![1/2,1/2,1/2,1/2]
  have hx : unitNormal x := by norm_num [unitNormal, x, Fin.sum_univ_succ]
  exact ⟨x,hx,(floor_slab_min x t hx ht hu).2.mpr ((orbit_iff _ _).mpr rfl)⟩

#print axioms floor_slab_min
#print axioms floor_slab_attained
end Cube4Maximum
