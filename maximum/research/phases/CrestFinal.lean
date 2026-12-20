import Late
import CrestBound

namespace Cube4Maximum
open Subdivision Filter Topology intervalIntegral
set_option maxHeartbeats 1600000

/-- Raise the last two magnitudes and renormalise. This preserves a strict
gap at every non-diagonal normal, including lower supports. -/
private theorem crest_closed (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (hl : 14/10 ≤ t) (hu : t ≤ 17/10)
    (hs : t < a+b+c+d) :
    graphAt a b c d t ≤ (2-t)^3/3-(a-d)^2/10^7 := by
  have hb : 0 < b := by
    by_contra! h
    have eb : b = 0 := by linarith
    have ec : c = 0 := by linarith
    have ed : d = 0 := by linarith
    rw [eb,ec,ed] at hn hs
    nlinarith
  let s (e : ℝ) := Real.sqrt (a^2+b^2+(max c e)^2+(max d e)^2)
  let v (e : ℝ) := max 1 (s e)
  let f (e : ℝ) := graphAt (a/v e) (b/v e) (max c e/v e) (max d e/v e) t
  have cv : Continuous v := by unfold v s; fun_prop
  have vp (e : ℝ) : 0 < v e := zero_lt_one.trans_le (le_max_left _ _)
  have cf : Continuous f := by
    unfold f graphAt
    apply Continuous.div
    · apply continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      apply continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      simp_rw [width_eq (a/v _) (b/v _) _ (div_pos (hb.trans_le hab) (vp _)) (div_pos hb (vp _))]
      fun_prop (disch := intro x; first | exact (vp _).ne' | exact (div_pos hb (vp _)).ne')
    · exact continuous_const.mul (continuous_const.div cv (fun e => (vp e).ne'))
    · intro e
      exact (mul_pos (by norm_num : (0:ℝ)<8) (div_pos (hb.trans_le hab) (vp _))).ne'
  have v0 : v 0 = 1 := by simp [v,s,max_eq_left hd,max_eq_left (hd.trans hcd),hn]
  let g (e : ℝ) := a/v e+b/v e+max c e/v e+max d e/v e
  have cg : Continuous g := by unfold g; fun_prop (disch := intro x; exact (vp _).ne')
  have gg : t < g 0 := by simpa [g,v0,max_eq_left hd,max_eq_left (hd.trans hcd)] using hs
  let p (e : ℝ) := (2-t)^3/3-(a/v e-max d e/v e)^2/10^7-f e
  have cp : Continuous p := by unfold p; fun_prop (disch := intro x; exact (vp _).ne')
  suffices 0 ≤ p 0 by
    simpa only [p,f,v0,div_one,max_eq_left hd,max_eq_left (hd.trans hcd),sub_nonneg] using this
  apply ge_of_tendsto (cp.continuousWithinAt (x := 0) (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
    mem_nhdsWithin_of_mem_nhds (cg.continuousAt.eventually (lt_mem_nhds gg))] with e he eb eg
  change 0 < e at he
  change e < b at eb
  have cc := pow_le_pow_left₀ (hd.trans hcd) (le_max_left c e) 2
  have dd := pow_le_pow_left₀ hd (le_max_left d e) 2
  have vg : 1 ≤ s e := Real.one_le_sqrt.mpr (by linarith)
  have eq : v e ^ 2 = a^2+b^2+(max c e)^2+(max d e)^2 := by
    rw [show v e = s e from max_eq_right vg]
    exact Real.sq_sqrt (by positivity)
  apply sub_nonneg.mpr
  exact crest_bound _ _ _ _ t (div_le_div_of_nonneg_right hab (vp e).le)
    (div_le_div_of_nonneg_right (max_le hbc eb.le) (vp e).le)
    (div_le_div_of_nonneg_right (max_le_max hcd le_rfl) (vp e).le)
    (div_pos (he.trans_le (le_max_right _ _)) (vp e))
    (by simp only [div_pow,← add_div]; exact div_eq_of_eq_mul (pow_ne_zero _ (vp e).ne') (by rw [one_mul,eq]))
    hl hu eg

private theorem crest_diag (t : ℝ) (hl : 14/10 ≤ t) (hu : t ≤ 17/10) :
    graphAt (1/2) (1/2) (1/2) (1/2) t = (2-t)^3/3 := by
  have e := graph_total (1/2) (1/2) (1/2) (1/2) t (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [allSigns,total,cuts,term,wall,liftI,row] at e
  simp (disch := linarith) only [ite_eq_right,add_zero] at e
  rw [ite_eq_left (show t ≤ 2 by linarith)] at e
  apply mul_left_cancel₀ (show t ≠ 0 by linarith)
  linarith only [e]

theorem crest_max (x : Vector4) (t : ℝ) (hx : unitNormal x) (ht : 14/10 ≤ t)
    (hu : t < 2) : volumeAt x t ≤ (2-t)^3/3 ∧
    (volumeAt x t = (2-t)^3/3 ↔ orbit x ![1/2,1/2,1/2,1/2]) := by
  rcases le_total (17/10) t with h|h
  · exact late_max x t hx h hu
  obtain ⟨ab,bc,cd,d⟩ := mag_sorted x
  have n := mag_unit x hx
  rw [orbit_sorted_iff x (1/2) (1/2) (1/2) (1/2) le_rfl le_rfl le_rfl (by norm_num)]
  by_cases eq : mag x 0 = mag x 3
  · have a : mag x 0 = 1/2 := by
      rw [show mag x 1 = mag x 0 by linarith,show mag x 2 = mag x 0 by linarith,← eq] at n
      nlinarith
    rw [volumeAt_graph _ _ hx,a,show mag x 1 = 1/2 by linarith,show mag x 2 = 1/2 by linarith,
      show mag x 3 = 1/2 by linarith,crest_diag t ht h]
    simp
  have lt : volumeAt x t < (2-t)^3/3 := by
    rcases le_or_gt (mag x 0 + mag x 1 + mag x 2 + mag x 3) t with s|s
    · have L : ∑ i, |x i| ≤ t := by
        rw [← Equiv.sum_comp (orderAbs x) (fun i => |x i|), Fin.sum_univ_four]
        exact s
      have z := (section_zero_iff x hx t (by linarith)).mpr L
      have v : volumeAt x t = 0 := by
        rw [← hausdorff_real x t hx]
        exact (congrArg ENNReal.toReal z).trans ENNReal.toReal_zero
      rw [v]
      exact div_pos (pow_pos (sub_pos.mpr hu) _) (by norm_num)
    rw [volumeAt_graph _ _ hx]
    exact (crest_closed _ _ _ _ _ ab bc cd d n ht h s).trans_lt
      (sub_lt_self _ (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr eq)) (by norm_num)))
  exact ⟨lt.le,iff_of_false lt.ne (fun h => eq (h.1.trans h.2.2.2.symm))⟩

#print axioms crest_max
end Cube4Maximum
