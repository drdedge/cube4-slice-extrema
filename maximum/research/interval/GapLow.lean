import IntervalA
namespace Cube4Maximum.IntervalA
open Set
set_option maxHeartbeats 1500000

private theorem bracket_low (v : ℝ) (hv : v ∈ U)
    (he : Q v (branchS (129/500) v) = 0) :
    0.6255045 < v ∧ v < 0.625505 := by
  have anti := q_anti (129/500) le_rfl (by norm_num)
  have mem {z : ℝ} (hz : z ∈ U) := s_bounds (129/500) z le_rfl (by norm_num) hz
  have sq (w : ℝ) : (branchS (129/500) w)^2 = (129/500:ℝ)^2*(3+w^2) := by
    unfold branchS
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have l : (0.6255045:ℝ) ∈ U := by norm_num [U]
  have r : (0.625505:ℝ) ∈ U := by norm_num [U]
  constructor
  · by_contra! h
    have hs : branchS (129/500) 0.6255045 < 0.475116361 := by
      nlinarith [sq 0.6255045]
    have hp := (anti_s _ l) (mem l) (by norm_num [S]) hs
    have q : 0 < Q (0.6255045:ℝ) 0.475116361 := by norm_num [Q]
    have hle := anti.antitoneOn hv l h
    exact (ne_of_gt ((q.trans hp).trans_le hle)) he
  · by_contra! h
    have hs : 0.4751164 < branchS (129/500) 0.625505 := by
      have hz := (mem r).1
      nlinarith [sq 0.625505]
    have hp := (anti_s _ r) (by norm_num [S]) (mem r) hs
    have q : Q (0.625505:ℝ) 0.4751164 < 0 := by norm_num [Q]
    have hle := anti.antitoneOn r hv h
    exact (ne_of_lt (hle.trans_lt (hp.trans q))) he

theorem gap_low (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) (63/100)) :
    branchVolume (129/500) u < branchVolume (129/500) 1 := by
  obtain ⟨v,h1,h2,_,_,he,hm⟩ := branch_peak (129/500) le_rfl (by norm_num)
  have h : branchVolume (129/500) u ≤ branchVolume (129/500) v := by
    by_cases e : u = v
    · rw [e]
    exact (hm u hu e).le
  apply h.trans_lt
  obtain ⟨lo,hi⟩ := bracket_low v ⟨h1.le,h2.le⟩ he
  have rt : Real.sqrt (3+(1:ℝ)^2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  let r := Real.sqrt (3+v^2)
  have rs : r^2 = 3+v^2 := Real.sq_sqrt (by positivity)
  have rp : 0 < r := by unfold r; positivity
  have rl : 1.84153628 < r := by nlinarith
  have rh : r < 1.84153646 := by nlinarith
  unfold branchVolume branchS
  rw [rt, div_lt_iff₀ (by linarith : 0 < 48*v)]
  change r * ((3+v-129/500*r)^3-(3-v-129/500*r)^3-3*(1+v-129/500*r)^3) < _
  have e1 : (3+v-129/500*r)^3 ≤ (3+0.625505-129/500*1.84153628:ℝ)^3 := by
    gcongr; linarith
  have e2 : (3-0.625505-129/500*1.84153646:ℝ)^3 ≤ (3-v-129/500*r)^3 := by
    gcongr
  have e3 : (1+0.6255045-129/500*1.84153646:ℝ)^3 ≤ (1+v-129/500*r)^3 := by
    gcongr
  have ev := mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub e1 e2) (mul_le_mul_of_nonneg_left e3 (by norm_num : (0:ℝ) ≤ 3))) rp.le
  apply ev.trans_lt
  linarith only [lo,rh]

#print axioms gap_low
end Cube4Maximum.IntervalA
