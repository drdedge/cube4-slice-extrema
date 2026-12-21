import SlabChord
import DiagSlabPositive
import DiagTailPositive
import Formula
import Pair
import SlabVolume

namespace Cube4Maximum
open MeasureTheory intervalIntegral
set_option maxHeartbeats 1200000

theorem slab_diagonal_value (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∫ z in (0:ℝ)..t, graphAt (1/2) (1/2) (1/2) (1/2) z) =
      4*t/3-2*t^3/3+t^4/4 := by
  have eq : (∫ z in (0:ℝ)..t, graphAt (1/2) (1/2) (1/2) (1/2) z) =
      ∫ z in (0:ℝ)..t, 4/3-2*z^2+z^3 := by
    rw [integral_of_le ht,integral_of_le ht]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    have h := graph_chamber (1/2) (1/2) (1/2) (1/2) z le_rfl le_rfl le_rfl
      (by norm_num) hz.1 (by linarith [hz.1]) (by linarith [hz.2])
    unfold chamber at h
    linarith only [h]
  rw [eq,integral_eq_sub_of_hasDerivAt (f := fun z => 4*z/3-2*z^3/3+z^4/4)]
  · ring
  · intro z _
    have h := hasDerivAt_id' z
    convert ((((h.const_mul 4).div_const 3).sub
      (((h.pow 3).const_mul 2).div_const 3)).add ((h.pow 4).div_const 4)) using 1
    ring
  · exact (by fun_prop : Continuous (fun z : ℝ => 4/3-2*z^2+z^3)).intervalIntegrable _ _

private theorem better_pair (t : ℝ) (ht : 23/100 ≤ t) (hu : t ≤ 3/5) :
    Real.sqrt 2*t-t^2/2 < 4*t/3-2*t^3/3+t^4/4 := by
  have r : Real.sqrt 2 < 14143/10000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have q : Real.sqrt 2 < 4/3-2*t^2/3+t^3/4+t/2 := by
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu))
      (show 0 ≤ 551/1200-t/4 by linarith)
    linarith
  linarith only [mul_lt_mul_of_pos_right q (by linarith : 0 < t)]

private theorem below_diagonal (t : ℝ) (ht : 23/100 ≤ t) (hu : t ≤ 82/100) :
    Pair.tail t (Pair.peak t) < 4*t/3-2*t^3/3+t^4/4 := by
  have hp : 0 < t := by linarith
  rw [Pair.peak_value hp (by linarith)]
  rcases le_total t (3/5) with h|h
  · have small : Real.sqrt 2*t ≤ 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]
    rw [ite_eq_left small]
    exact better_pair t ht h
  · have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))
      (show 0 ≤ -t^2/4+187*t/600+31967/30000 by nlinarith)
    have bound : (1+t^2)/2 < 4*t/3-2*t^3/3+t^4/4 := by linarith only [q,hu]
    split
    · have z : (Real.sqrt 2*t)^2 = 2*t^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg (Real.sqrt 2*t-1)]
    · exact bound

private theorem diagonal_of_bound (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (hl : 23/100 ≤ t) (hu : t ≤ 82/100)
    (bound : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 ≤ d → 0 < c →
      a^2+b^2+c^2+d^2=1 →
      (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-(∫ z in (0:ℝ)..t, graphAt a b c d z))) :
    volume (slabSet x t) ≤ ENNReal.ofReal (4*t/3-2*t^3/3+t^4/4) ∧
    (volume (slabSet x t) = ENNReal.ofReal (4*t/3-2*t^3/3+t^4/4) ↔
      orbit x ![1/2,1/2,1/2,1/2]) := by
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have ht : 0 < t := by linarith
  have hs := below_diagonal t hl hu
  have nn : 0 ≤ slabAt x t :=
    integral_nonneg ht.le fun s _ => volumeAt_nonneg x s
  have pos : 0 ≤ 4*t/3-2*t^3/3+t^4/4 := by
    nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith) ht.le,
      sq_nonneg (t^2)]
  rw [volume_slab4 x t hx ht.le, ENNReal.ofReal_eq_ofReal_iff nn pos,
    orbit_sorted_iff x (1/2) _ _ _ le_rfl le_rfl le_rfl (by norm_num)]
  have e : slabAt x t = ∫ z in (0:ℝ)..t, graphAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) z :=
    integral_congr (fun z _ => volumeAt_graph x z hx)
  rcases (hd.trans hcd).eq_or_lt with hc|hc
  · have ed : mag x 3 = 0 := by linarith
    have hb := hd.trans (hcd.trans hbc)
    rw [← hc,ed] at hn e
    norm_num at hn
    have nx : unitNormal ![mag x 0,mag x 1,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using hn
    have p : slabAt x t = slabAt ![mag x 0,mag x 1,0,0] t := by
      rw [e]
      apply integral_congr
      intro z _
      rw [volumeAt_graph _ _ nx,mag_of_sorted ![mag x 0,mag x 1,0,0] hab hb le_rfl le_rfl]
      rfl
    have ub := (Pair.envelope _ _ _ hab hb hn ht (by linarith)).2.1
    rw [← p] at ub
    exact ⟨ENNReal.ofReal_le_ofReal (ub.trans hs.le),iff_of_false
      (ub.trans_lt hs).ne (fun h => by linarith [h.2.2.2])⟩
  · have q := bound _ _ _ _ hab hbc hcd hd hc hn
    rw [← e] at q
    refine ⟨ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (mag x 0-mag x 3)]),?_⟩
    constructor
    · intro eq
      have ad : mag x 0 = mag x 3 := by
        by_contra h
        linarith only [q,eq,sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
      have b : mag x 1 = mag x 3 := by linarith
      have c : mag x 2 = mag x 3 := by linarith
      rw [ad,b,c] at hn ⊢
      have d : mag x 3 = 1/2 := by nlinarith
      exact ⟨d,d,d,d⟩
    · rintro ⟨a,b,c,d⟩
      rw [e,a,b,c,d]
      exact slab_diagonal_value t ht.le (by linarith)

theorem diagonal_slab_max (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (hl : 23/100 ≤ t) (hu : t ≤ 82/100) :
    volume (slabSet x t) ≤ ENNReal.ofReal (4*t/3-2*t^3/3+t^4/4) ∧
    (volume (slabSet x t) = ENNReal.ofReal (4*t/3-2*t^3/3+t^4/4) ↔
      orbit x ![1/2,1/2,1/2,1/2]) := by
  apply diagonal_of_bound x hx hl hu
  rcases le_total t (54/100) with h|h
  · exact slab_chord_closed t (diagSlab_positive t hl h)
  · exact slab_chord_closed t (diagTail_positive t h hu)

theorem diagonal_slab_attained (t : ℝ) (hl : 23/100 ≤ t) (hu : t ≤ 82/100) :
    let x : Vector4 := ![1/2,1/2,1/2,1/2]
    unitNormal x ∧ volume (slabSet x t) = ENNReal.ofReal (4*t/3-2*t^3/3+t^4/4) := by
  intro x
  have hx : unitNormal x := by norm_num [unitNormal,x,Fin.sum_univ_four]
  exact ⟨hx,(diagonal_slab_max x hx hl hu).2.mpr ((orbit_iff _ _).mpr rfl)⟩

#print axioms diagonal_slab_max
#print axioms diagonal_slab_attained
end Cube4Maximum
