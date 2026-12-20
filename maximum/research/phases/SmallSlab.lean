import SmallPositive
import WiderPositive
import Pair
import SlabVolume

namespace Cube4Maximum
open Filter Topology MeasureTheory intervalIntegral
set_option maxHeartbeats 1200000

/-- The small-offset certificate has a strict margin even as the fourth
coordinate tends to zero. -/
private theorem small_strict (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (hn : a^2+b^2+c^2+d^2=1) (ht : 0 < t) (hu : t ≤ 5/29) :
    (∫ z in (0:ℝ)..t, graphAt a b c d z) < Real.sqrt 2*t-t^2/2 := by
  have hb := hc.trans_le hbc
  let s := a+b
  have hs : 1 ≤ s := by
    unfold s
    nlinarith [mul_le_mul hbc (hbc.trans hab) hc.le hb.le,
      mul_le_mul (hcd.trans hbc) (hcd.trans (hbc.trans hab)) hd hb.le]
  let S (e : ℝ) := a^2+b^2+c^2+(max d e)^2
  let f (e : ℝ) := ∫ z in (0:ℝ)..(t-e), graphAt a b c (max d e) z
  have cf : Continuous f := by
    apply continuous_parametric_intervalIntegral_of_continuous _ (by fun_prop)
    unfold Function.uncurry graphAt
    apply Continuous.div_const
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    simp_rw [width_eq _ _ _ (hb.trans_le hab) hb]
    fun_prop
  -- On the complementary cone use a quadratic in t, strictly below
  -- the equal pair on [1/7, 5/29] by the chord comparison.
  by_cases hcone : s < 7*t
  · let g (e : ℝ) := 1104*S e + 39840*(t-e)^2 - 10000*S e*f e
    have h : 0 ≤ g 0 := by
      have cg : Continuous g := by unfold g S; fun_prop
      apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      have eps : 0 < t-s/7 := by linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds eps)] with e he hec het
      change 0 < e at he
      change e < c at hec
      change e < t-s/7 at het
      exact sub_nonneg.mpr (wider_positive _ _ _ (max d e) (t-e) hab hbc (max_le hcd hec.le)
        (he.trans_le (le_max_right _ _)) (by linarith) (by change s < _; linarith))
    simp only [g,S,f,sub_zero,max_eq_left hd,hn] at h
    have root : 14142/10000 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    nlinarith only [h, mul_lt_mul_of_pos_right root ht, ht, hu,
      mul_nonneg (show 0 ≤ t-1/7 by linarith) (show 0 ≤ 5/29-t by linarith)]
  let g (e : ℝ) := (t-e)*(192*(20*s^2-17*s*(t-e)+28*S e)-c^2) - 34*s*S e*(192*f e)
  have h : 0 ≤ g 0 := by
    have cg : Continuous g := by unfold g S; fun_prop
    apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with e he hec het
    change 0 < e at he
    change e < c at hec
    change e < t at het
    exact small_positive _ _ _ (max d e) (t-e) hab hbc (max_le hcd hec.le)
      (he.trans_le (le_max_right _ _)) (sub_pos.mpr het) (by change _ < s; linarith)
  simp only [g,S,f,sub_zero,max_eq_left hd,hn] at h
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have upper : s ≤ Real.sqrt 2 := by
    unfold s
    nlinarith [sq_nonneg (a-b),sq_nonneg c,sq_nonneg d,Real.sqrt_nonneg 2]
  have gap : 20*s^2+28 ≤ 34*s*Real.sqrt 2 := by
    have pos : 0 ≤ 20*s-14*Real.sqrt 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) pos]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ s by linarith)
  nlinarith only [h,mul_le_mul_of_nonneg_left gap ht.le,show 0 < t*c^2 by positivity]

theorem wider_slab_max (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ 5/29) :
    volume (slabSet x t) ≤ ENNReal.ofReal (Real.sqrt 2*t-t^2/2) ∧
    (volume (slabSet x t) = ENNReal.ofReal (Real.sqrt 2*t-t^2/2) ↔
      orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]) := by
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have r : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have lo := (slab_minimum x hx ht (by nlinarith)).1
  have pos : 0 ≤ Real.sqrt 2*t-t^2/2 := by nlinarith
  rw [volume_slab4 x t hx ht.le, ENNReal.ofReal_eq_ofReal_iff (ht.le.trans lo) pos,
    orbit_sorted_iff x (Real.sqrt 2/2) _ 0 0 le_rfl (by positivity) le_rfl le_rfl]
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
    have peak : Pair.peak t = Real.sqrt 2 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      nlinarith [mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg 2)]
    obtain ⟨_,ub,_,iff⟩ := Pair.envelope _ _ _ hab hb hn ht (by linarith)
    rw [peak,Pair.diagonal] at ub iff
    rw [p,iff]
    refine ⟨ENNReal.ofReal_le_ofReal ub,?_⟩
    constructor
    · intro h
      obtain ⟨a,b⟩ := Pair.sum_injective hab (le_refl (Real.sqrt 2/2)) hn
        (by nlinarith) (by linarith)
      exact ⟨a,b,hc.symm,ed⟩
    · rintro ⟨a,b,_⟩
      linarith
  · have h := small_strict _ _ _ _ _ hab hbc hcd hd hc hn ht hu
    rw [e]
    exact ⟨ENNReal.ofReal_le_ofReal h.le,iff_of_false h.ne (fun he => hc.ne' he.2.2.1)⟩

theorem wider_slab_attained (t : ℝ) (ht : 0 < t) (hu : t ≤ 5/29) :
    let x : Vector4 := ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]
    unitNormal x ∧ volume (slabSet x t) = ENNReal.ofReal (Real.sqrt 2*t-t^2/2) := by
  intro x
  have hx : unitNormal x := by
    simp [x,unitNormal,Fin.sum_univ_four,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  exact ⟨hx,(wider_slab_max x hx ht hu).2.mpr ((orbit_iff _ _).mpr rfl)⟩

theorem small_slab_max (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ 1/7) :
    volume (slabSet x t) ≤ ENNReal.ofReal (Real.sqrt 2*t-t^2/2) ∧
    (volume (slabSet x t) = ENNReal.ofReal (Real.sqrt 2*t-t^2/2) ↔
      orbit x ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]) := by
  exact wider_slab_max x hx ht (by linarith)

theorem small_slab_attained (t : ℝ) (ht : 0 < t) (hu : t ≤ 1/7) :
    let x : Vector4 := ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]
    unitNormal x ∧ volume (slabSet x t) = ENNReal.ofReal (Real.sqrt 2*t-t^2/2) := by
  exact wider_slab_attained t ht (by linarith)

#print axioms small_slab_max
#print axioms small_slab_attained
#print axioms wider_slab_max
#print axioms wider_slab_attained
end Cube4Maximum
