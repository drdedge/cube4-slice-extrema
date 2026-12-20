import SlabInt

namespace Cube4Maximum
open Filter Topology intervalIntegral

set_option maxHeartbeats 1400000

/-- Discard the quartic correction using the factor (2-L)², retaining
a uniform strict margin away from the diagonal. -/
theorem bridge_gap (L K a b c d t : ℝ) (hl : 1 ≤ L) (hu : L ≤ 2) (ht : 4/23 ≤ t)
    (hk : K = 16 ∨ (K = 21 ∧ 7/5 ≤ L))
    (hp : 0 ≤ 10000*(384*L^2-32*L^4-192*t^2*(L^2+4)+384*L*t^3+K*(4-L^2)^2)-
      (a-d)^2-80000*L*(48*graphAt a b c d t)) :
    (a-d)^2 ≤ 8000000*(4/3-2*t^2+t^3-graphAt a b c d t) := by
  have corr : 0 ≤ 32*L*(L+4)+192*t^2-K*(2+L)^2 := by
    rcases hk with rfl|⟨rfl,h⟩ <;> nlinarith
  let u := 4/3-2*t^2+t^3-graphAt a b c d t
  have gap : (a-d)^2 ≤ 3840000*L*u := by
    unfold u
    linarith only [hp,mul_nonneg (sq_nonneg (2-L)) corr]
  have h : 0 ≤ u :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans gap) (by linarith)
  exact gap.trans (mul_le_mul_of_nonneg_right (by linarith) h)

/-- Perturb the fourth coordinate and normalise back to the sphere. -/
theorem bridge_closed (t : ℝ) (bound : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c →
    0 < d → a^2+b^2+c^2+d^2=1 → (a-d)^2 ≤ 8000000*(4/3-2*t^2+t^3-graphAt a b c d t))
    (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hc : 0 < c) (hn : a^2+b^2+c^2+d^2=1) :
    (a-d)^2 ≤ 8000000*(4/3-2*t^2+t^3-graphAt a b c d t) := by
  rcases hd.eq_or_lt with he|hp
  · subst d
    norm_num at hn
    have hb := hc.trans_le hbc
    have ha := hb.trans_le hab
    let q (e : ℝ) := Real.sqrt (1+e^2)
    have hq (e : ℝ) : 0 < q e := by unfold q; positivity
    have cq : Continuous q := by unfold q; fun_prop
    let f (e : ℝ) := graphAt (a/q e) (b/q e) (c/q e) (e/q e) t
    have cf : Continuous f := by
      unfold f graphAt
      apply Continuous.div
      · apply continuous_parametric_intervalIntegral_of_continuous'
        unfold Function.uncurry
        apply continuous_parametric_intervalIntegral_of_continuous'
        unfold Function.uncurry
        simp_rw [width_eq _ _ _ (div_pos ha (hq _)) (div_pos hb (hq _))]
        fun_prop (disch := intro x; first | exact (hq _).ne' | exact (div_pos hb (hq _)).ne')
      · exact continuous_const.mul (continuous_const.div cq (fun e => (hq e).ne'))
      · intro e
        exact (mul_pos (by norm_num : (0:ℝ) < 8) (div_pos ha (hq e))).ne'
    let g (e : ℝ) := 8000000*(4/3-2*t^2+t^3-f e) - (a/q e-e/q e)^2
    have cg : Continuous g := by unfold g; fun_prop (disch := intro x; first | exact (hq _).ne' | exact (div_pos hb (hq _)).ne')
    suffices 0 ≤ g 0 by simpa [g,f,q,sub_nonneg] using this
    apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)]
      with e he hec
    change 0 < e at he
    change e < c at hec
    refine sub_nonneg.mpr (bound _ _ _ _ (div_le_div_of_nonneg_right hab (hq e).le)
      (div_le_div_of_nonneg_right hbc (hq e).le)
      (div_le_div_of_nonneg_right hec.le (hq e).le) (div_pos he (hq e)) ?_)
    simp only [div_pow, ← add_div, hn, show q e ^ 2 = 1+e^2 from Real.sq_sqrt (by positivity)]
    exact div_self (by positivity)
  · exact bound a b c d hab hbc hcd hp hn

#print axioms bridge_gap
#print axioms bridge_closed
end Cube4Maximum
