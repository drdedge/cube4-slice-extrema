import SlabWinners
import SmallSlab
import HighSlab
import Phase4

namespace Cube4Maximum.SlabPeak
open MeasureTheory Set
set_option maxHeartbeats 2000000

/-- The breakpoints are the pair-to-diagonal and diagonal-to-moving-pair crossings. -/
noncomputable def value (u v t : ℝ) : ℝ :=
  if t ≤ u then pair t else if t ≤ v then diag t else if t < 1 then moving t else 1

/-- The unit normal is implicit in the statement of the maximum theorem.
At a crossing both adjacent orbits occur. -/
def winner (u v t : ℝ) (x : Vector4) : Prop :=
  t = 0 ∨
  (t ≤ u ∧ orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]) ∨
  ((u ≤ t ∧ t ≤ v) ∧ orbit x ![1/2,1/2,1/2,1/2]) ∨
  ((v ≤ t ∧ t < 1) ∧ mag x 2 = 0 ∧ mag x 3 = 0 ∧ mag x 0 + mag x 1 = 1/t) ∨
  (1 ≤ t ∧ ∑ i, |x i| ≤ t)

private theorem moving_iff (x : Vector4) (hx : unitNormal x) (a b t : ℝ) (ab : b ≤ a)
    (hb : 0 ≤ b) (s : a+b = 1/t) (n : unitNormal ![a,b,0,0]) :
    orbit x ![a,b,0,0] ↔ mag x 2 = 0 ∧ mag x 3 = 0 ∧ mag x 0 + mag x 1 = 1/t := by
  rw [orbit_sorted_iff x a b 0 0 ab hb le_rfl le_rfl]
  constructor
  · rintro ⟨l,r,c,d⟩
    exact ⟨c,d,by rw [l,r,s]⟩
  · rintro ⟨c,d,sum⟩
    have hn := mag_unit x hx
    rw [c,d] at hn
    norm_num at hn
    have m : a^2+b^2 = 1 := by simpa [unitNormal,Fin.sum_univ_four] using n
    obtain ⟨l,r⟩ := Pair.sum_injective (mag_sorted x).1 ab hn m (sum.trans s.symm)
    exact ⟨l,r,c,d⟩

private theorem lift_result {t P : ℝ} {y : Vector4} (ht : 0 ≤ t) (res : result t P y) :
    (∃ z : Vector4, unitNormal z ∧ volume (slabSet z t) = ENNReal.ofReal (max P (diag t))) ∧
    ∀ x : Vector4, unitNormal x →
      volume (slabSet x t) ≤ ENNReal.ofReal (max P (diag t)) ∧
      (volume (slabSet x t) = ENNReal.ofReal (max P (diag t)) ↔
        (diag t ≤ P ∧ orbit x y) ∨ (P ≤ diag t ∧ orbit x ![1/2,1/2,1/2,1/2])) := by
  obtain ⟨⟨z,hz,ez⟩,ext⟩ := res
  refine ⟨⟨z,hz,by rw [volume_slab4 _ _ hz ht,ez]⟩,?_⟩
  intro x hx
  obtain ⟨ub,eq⟩ := ext x hx
  have nn : 0 ≤ slabAt x t := intervalIntegral.integral_nonneg ht fun s _ => volumeAt_nonneg x s
  rw [volume_slab4 _ _ hx ht, ENNReal.ofReal_eq_ofReal_iff nn (nn.trans ub)]
  exact ⟨ENNReal.ofReal_le_ofReal ub,eq⟩

/-- Maximum volume of a centred slab of the unit four-cube at every nonnegative
width, with attainment and all equality cases including zero and saturation. -/
theorem maximum :
    ∃ u ∈ Ioo (2220040132/10000000000 : ℝ) (2220040133/10000000000),
    ∃ v ∈ Ioo (8289090603/10000000000 : ℝ) (8289090604/10000000000),
    ∀ t : ℝ, 0 ≤ t →
      (∃ z : Vector4, unitNormal z ∧ volume (slabSet z t) = ENNReal.ofReal (value u v t)) ∧
      ∀ x : Vector4, unitNormal x →
        volume (slabSet x t) ≤ ENNReal.ofReal (value u v t) ∧
        (volume (slabSet x t) = ENNReal.ofReal (value u v t) ↔ winner u v t x) := by
  obtain ⟨u,hu,early⟩ := early_cross
  obtain ⟨v,hv,late⟩ := late_cross
  refine ⟨u,hu,v,hv,?_⟩
  intro t ht
  obtain ⟨ul,uh⟩ := hu
  obtain ⟨vl,vh⟩ := hv
  rcases ht.eq_or_lt with h|hp
  · subst t
    have zero : value u v 0 = 0 := by simp [value,show 0 ≤ u by linarith only [ul],pair]
    rw [zero,ENNReal.ofReal_zero]
    have n : unitNormal ![1,0,0,0] := by norm_num [unitNormal,Fin.sum_univ_four]
    refine ⟨⟨_,n,volume_slab_zero _ n⟩,?_⟩
    intro x hx
    simp [volume_slab_zero x hx,winner]
  rcases le_or_gt 1 t with full|small
  · have a : u < t := by linarith only [uh, full]
    have b : v < t := by linarith only [vh, full]
    simpa [value,winner,hp.ne',a.not_ge,b.not_ge,full,full.not_gt] using slab_max_high t full
  rcases le_or_gt t (5/29) with lo|lo
  · have a : t < u := by linarith only [ul, lo]
    have b : t < v := by linarith only [vl, lo]
    simp only [value,a.le,ite_true,winner,hp.ne',a.not_ge,b.not_ge,small.not_ge,
      false_and,true_and,false_or,or_false]
    obtain ⟨n,e⟩ := wider_slab_attained t hp lo
    exact ⟨⟨_,n,e⟩,fun x hx => wider_slab_max x hx hp lo⟩
  rcases le_or_gt t (23/100) with mid|mid
  · have b : t < v := by linarith only [vl, mid]
    obtain ⟨p,q⟩ := early t ⟨lo.le,mid⟩
    have w : value u v t = max (pair t) (diag t) := by
      rw [value,ite_eq_left b.le]
      split
      · exact (max_eq_left (p.mpr ‹t ≤ u›)).symm
      · exact (max_eq_right (q.mpr (le_of_not_ge ‹¬t ≤ u›))).symm
    rw [w]
    simpa only [winner,hp.ne',b.le,b.not_ge,small.not_ge,false_and,and_true,false_or,
      or_false,p,q] using lift_result ht (early_max t lo.le mid)
  rcases le_or_gt t (82/100) with hi|hi
  · have a : u < t := by linarith only [uh, mid]
    have b : t < v := by linarith only [vl, hi]
    simp only [value,winner,hp.ne',a.not_ge,a.le,b.le,b.not_ge,small.not_ge,ite_false,
      ite_true,false_and,true_and,false_or,or_false]
    obtain ⟨n,e⟩ := diagonal_slab_attained t mid.le hi
    exact ⟨⟨_,n,e⟩,fun x hx => diagonal_slab_max x hx mid.le hi⟩
  have a : u < t := by linarith only [uh, mid]
  rcases le_or_gt t (Real.sqrt (9/10)) with tail|tail
  · obtain ⟨p,q⟩ := late t ⟨hi.le,tail⟩
    obtain ⟨A,B,ab,hb,s,n,res⟩ := late_max t hi.le tail
    have w : value u v t = max (moving t) (diag t) := by
      simp only [value,a.not_ge,ite_false,small,ite_true]
      split
      · exact (max_eq_right (p.mpr ‹t ≤ v›)).symm
      · exact (max_eq_left (q.mpr (le_of_not_ge ‹¬t ≤ v›))).symm
    rw [w]
    obtain ⟨att,ext⟩ := lift_result ht res
    refine ⟨att,fun x hx => ?_⟩
    obtain ⟨ub,eq⟩ := ext x hx
    refine ⟨ub,eq.trans ?_⟩
    simp only [winner,hp.ne',a.not_ge,a.le,small,small.not_ge,false_and,true_and,and_true,
      false_or,or_false,p,q,moving_iff x hx A B t ab hb s n]
    exact or_comm
  have b : v < t := by
    have : 9/10 < Real.sqrt (9/10) := by
      nlinarith [Real.sqrt_nonneg (9/10),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9/10)]
    linarith
  obtain ⟨A,B,ab,hb,s,n,e,ext⟩ := high_slab_max hp
    (Real.sqrt_le_iff.mp tail.le).2 small
  simp only [value,a.not_ge,b.not_ge,small,ite_false,ite_true]
  refine ⟨⟨_,n,e⟩,fun x hx => ?_⟩
  simpa only [winner,hp.ne',a.not_ge,b.not_ge,b.le,small,small.not_ge,false_and,true_and,
    and_false,false_or,or_false,moving_iff x hx A B t ab hb s n,moving] using ext x hx

#print axioms maximum
end Cube4Maximum.SlabPeak
