import IntervalA
namespace Cube4Maximum.IntervalA
open Set
set_option maxHeartbeats 1500000

private theorem bracket_left (v : ℝ) (hv : v ∈ U)
    (he : Q v (branchS (2581852/10000000) v) = 0) :
    0.623334086900 < v ∧ v < 0.623334086902 := by
  have anti := q_anti (2581852/10000000) (by norm_num) (by norm_num)
  have mem {z : ℝ} (hz : z ∈ U) := s_bounds (2581852/10000000) z (by norm_num) (by norm_num) hz
  have sq (w : ℝ) : (branchS (2581852/10000000) w)^2 = (2581852/10000000:ℝ)^2*(3+w^2) := by
    unfold branchS
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have l : (0.623334086900:ℝ) ∈ U := by norm_num [U]
  have r : (0.623334086902:ℝ) ∈ U := by norm_num [U]
  constructor
  · by_contra! h
    have hs : branchS (2581852/10000000) 0.623334086900 < 0.47526736832802 := by
      nlinarith [sq 0.623334086900]
    have hp := (anti_s _ l) (mem l) (by norm_num [S]) hs
    have q : 0 < Q (0.623334086900:ℝ) 0.47526736832802 := by norm_num [Q]
    have hle := anti.antitoneOn hv l h
    exact (ne_of_gt ((q.trans hp).trans_le hle)) he
  · by_contra! h
    have hs : 0.47526736832818 < branchS (2581852/10000000) 0.623334086902 := by
      have hz := (mem r).1
      nlinarith [sq 0.623334086902]
    have hp := (anti_s _ r) (by norm_num [S]) (mem r) hs
    have q : Q (0.623334086902:ℝ) 0.47526736832818 < 0 := by norm_num [Q]
    have hle := anti.antitoneOn r hv h
    exact (ne_of_lt (hle.trans_lt (hp.trans q))) he

private theorem gap_left (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) (63/100)) :
    branchVolume (2581852/10000000) u < branchVolume (2581852/10000000) 1 := by
  obtain ⟨v,h1,h2,_,_,he,hm⟩ := branch_peak (2581852/10000000) (by norm_num) (by norm_num)
  have h : branchVolume (2581852/10000000) u ≤ branchVolume (2581852/10000000) v := by
    by_cases e : u = v
    · rw [e]
    exact (hm u hu e).le
  apply h.trans_lt
  obtain ⟨lo,hi⟩ := bracket_left v ⟨h1.le,h2.le⟩ he
  have rt : Real.sqrt (3+(1:ℝ)^2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  let r := Real.sqrt (3+v^2)
  have rs : r^2 = 3+v^2 := Real.sq_sqrt (by positivity)
  have rp : 0 < r := by unfold r; positivity
  have rl : 1.840800202056 < r := by nlinarith
  have rh : r < 1.840800202058 := by nlinarith
  unfold branchVolume branchS
  rw [rt, div_lt_iff₀ (by linarith : 0 < 48*v)]
  change r * ((3+v-2581852/10000000*r)^3-(3-v-2581852/10000000*r)^3-3*(1+v-2581852/10000000*r)^3) < _
  have e1 : (3+v-2581852/10000000*r)^3 ≤ (3+0.623334086902-2581852/10000000*1.840800202056:ℝ)^3 := by
    gcongr; linarith
  have e2 : (3-0.623334086902-2581852/10000000*1.840800202058:ℝ)^3 ≤ (3-v-2581852/10000000*r)^3 := by
    gcongr
  have e3 : (1+0.623334086900-2581852/10000000*1.840800202058:ℝ)^3 ≤ (1+v-2581852/10000000*r)^3 := by
    gcongr
  have ev := mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub e1 e2) (mul_le_mul_of_nonneg_left e3 (by norm_num : (0:ℝ) ≤ 3))) rp.le
  apply ev.trans_lt
  linarith only [lo,rh]


-- The upper endpoint has a rational witness with rational radial factor.
theorem bracket_transition :
    (∀ u ∈ Set.Icc (1/2:ℝ) (63/100),
      branchVolume (2581852/10000000) u < branchVolume (2581852/10000000) 1) ∧
    ∃ u ∈ Set.Icc (1/2:ℝ) (63/100),
      branchVolume (2581853/10000000) 1 < branchVolume (2581853/10000000) u := by
  refine ⟨gap_left,1517774103911/2434934000000,by norm_num,?_⟩
  have hr : Real.sqrt (3+(1517774103911/2434934000000:ℝ)^2) =
      4482225896089/2434934000000 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have rt : Real.sqrt (3+(1:ℝ)^2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  unfold branchVolume branchS
  rw [hr,rt]
  norm_num

#print axioms bracket_transition
end Cube4Maximum.IntervalA
