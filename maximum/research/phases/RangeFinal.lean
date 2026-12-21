import LateTriple
import RangeBound
import Support
import MinOrbit

namespace Cube4Maximum
open Subdivision Filter Topology intervalIntegral
set_option maxHeartbeats 1600000

/-- Raise the last two magnitudes and renormalise. This preserves a strict
gap outside the two candidate orbits, including lower supports. -/
private theorem range_closed (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (hl : 129/100 ≤ t) (hu : t ≤ 14/10)
    (hs : t < a+b+c+d) :
    graphAt a b c d t ≤ (2-t)^3/3-(a-d)^2/10^7 ∨
    graphAt a b c d t ≤ 3*Real.sqrt 3/8*(Real.sqrt 3-t)^2-((a-c)^2+d^2)/10^7 := by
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
  let p (e : ℝ) := max ((2-t)^3/3-(a/v e-max d e/v e)^2/10^7)
      (3*Real.sqrt 3/8*(Real.sqrt 3-t)^2-((a/v e-max c e/v e)^2+(max d e/v e)^2)/10^7)-f e
  have cp : Continuous p := by unfold p; fun_prop (disch := intro x; exact (vp _).ne')
  suffices 0 ≤ p 0 by
    simpa only [p,f,v0,div_one,max_eq_left hd,max_eq_left (hd.trans hcd),sub_nonneg,le_max_iff] using this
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
  apply le_max_iff.mpr
  exact range_bound _ _ _ _ t (div_le_div_of_nonneg_right hab (vp e).le)
    (div_le_div_of_nonneg_right (max_le hbc eb.le) (vp e).le)
    (div_le_div_of_nonneg_right (max_le_max hcd le_rfl) (vp e).le)
    (div_pos (he.trans_le (le_max_right _ _)) (vp e))
    (by simp only [div_pow,← add_div]; exact div_eq_of_eq_mul (pow_ne_zero _ (vp e).ne') (by rw [one_mul,eq]))
    hl hu eg

theorem range_max (t : ℝ) (hl : 129/100 ≤ t) (hu : t ≤ 14/10) :
    let r := Real.sqrt 3/3
    let D := (2-t)^3/3
    let T := 3*Real.sqrt 3*(Real.sqrt 3-t)^2/8
    (∃ y : Vector4, unitNormal y ∧ volumeAt y t = max D T) ∧
    ∀ x : Vector4, unitNormal x →
      volumeAt x t ≤ max D T ∧
      (volumeAt x t = max D T ↔
        (T ≤ D ∧ orbit x ![1/2,1/2,1/2,1/2]) ∨ (D ≤ T ∧ orbit x ![r,r,r,0])) := by
  intro r D T
  have hr : 0 ≤ r := by unfold r; positivity
  have sq : r^2 = 1/3 := by unfold r; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨nd,ed⟩ := late_diag t (by linarith) (by linarith)
  obtain ⟨nt,et⟩ := late_triple t (by linarith)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3])
  constructor
  · rcases le_total D T with h|h
    · exact ⟨_,nt,et.trans (max_eq_right h).symm⟩
    · exact ⟨_,nd,ed.trans (max_eq_left h).symm⟩
  intro x hx
  obtain ⟨ab,bc,cd,d⟩ := mag_sorted x
  have n := mag_unit x hx
  have lb : D ≤ max D T := le_max_left _ _
  have lt : T ≤ max D T := le_max_right _ _
  have forward : volumeAt x t ≤ max D T ∧ (volumeAt x t = max D T →
      (T ≤ D ∧ orbit x ![1/2,1/2,1/2,1/2]) ∨ (D ≤ T ∧ orbit x ![r,r,r,0])) := by
    rcases le_or_gt (mag x 0 + mag x 1 + mag x 2 + mag x 3) t with s|s
    · have L : ∑ i, |x i| ≤ t := by
        rw [← Equiv.sum_comp (orderAbs x) (fun i => |x i|), Fin.sum_univ_four]
        exact s
      have z := (section_zero_iff x hx t (by linarith)).mpr L
      have v : volumeAt x t = 0 := by
        rw [← hausdorff_real x t hx]
        exact (congrArg ENNReal.toReal z).trans ENNReal.toReal_zero
      have low : 0 < D := div_pos (pow_pos (by linarith) _) (by norm_num)
      exact ⟨by linarith, fun _ => by exfalso; linarith⟩
    rw [volumeAt_graph _ _ hx]
    rcases range_closed _ _ _ _ _ ab bc cd d n hl hu s with h|h
    · have gap := sq_nonneg (mag x 0-mag x 3)
      unfold D at lb lt ⊢
      refine ⟨by linarith only [h,lb,gap],fun he => .inl ⟨by linarith only [h,he,lt,gap,lb],?_⟩⟩
      have eq : mag x 0 = mag x 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h,lb,he,gap]))
      rw [orbit_sorted_iff _ _ _ _ _ le_rfl le_rfl le_rfl (by norm_num)]
      have a : mag x 0 = 1/2 := by
        rw [show mag x 1 = mag x 0 by linarith,show mag x 2 = mag x 0 by linarith,← eq] at n
        nlinarith
      exact ⟨a,by linarith,by linarith,by linarith⟩
    · have gap := sq_nonneg (mag x 0-mag x 2)
      have dg := sq_nonneg (mag x 3)
      unfold T at lb lt ⊢
      refine ⟨by linarith only [h,lt,gap,dg],fun he => .inr ⟨by linarith only [h,he,lt,gap,dg,lb],?_⟩⟩
      have eq : mag x 0 = mag x 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h,lt,he,gap,dg]))
      have ed0 : mag x 3 = 0 := sq_eq_zero_iff.mp (by linarith only [h,lt,he,gap,dg])
      rw [orbit_sorted_iff _ _ _ _ _ le_rfl le_rfl hr le_rfl]
      have a : mag x 0 = r := by
        rw [show mag x 1 = mag x 0 by linarith,← eq,ed0] at n
        nlinarith
      exact ⟨a,by linarith,by linarith,ed0⟩
  refine ⟨forward.1,forward.2,?_⟩
  rintro (⟨h,e⟩|⟨h,e⟩)
  · rw [max_eq_left h,volumeAt_graph _ _ hx,(orbit_iff _ _).mp e,← volumeAt_graph _ _ nd,ed]
  · rw [max_eq_right h,volumeAt_graph _ _ hx,(orbit_iff _ _).mp e,← volumeAt_graph _ _ nt,et]

#print axioms range_max

theorem range_phase :
    ∃ s ∈ Set.Ioo (139/100 : ℝ) (7/5), ∀ t ∈ Set.Icc (129/100 : ℝ) (7/5),
      ∀ x : Vector4, unitNormal x →
        ((∀ y : Vector4, unitNormal y → volumeAt y t ≤ volumeAt x t) ↔
          (s ≤ t ∧ orbit x ![1/2,1/2,1/2,1/2]) ∨
          (t ≤ s ∧ orbit x ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,0])) := by
  obtain ⟨s,hs,cross⟩ := late_cross
  refine ⟨s,hs,?_⟩
  intro t ht x hx
  obtain ⟨a,_,b⟩ := cross t ht
  obtain ⟨⟨y,hy,ey⟩,bound⟩ := range_max t ht.1 (by linarith [ht.2])
  obtain ⟨ub,eq⟩ := bound x hx
  unfold lateGap at a b
  rw [sub_pos] at a
  rw [sub_neg] at b
  rw [show s ≤ t ↔ ¬ t < s from not_lt.symm,← a,not_lt,show t ≤ s ↔ ¬ s < t from not_lt.symm,← b,not_lt,← eq]
  constructor
  · intro h
    exact le_antisymm ub (ey ▸ h y hy)
  · intro h z hz
    rw [h]
    exact (bound z hz).1

#print axioms range_phase
end Cube4Maximum
