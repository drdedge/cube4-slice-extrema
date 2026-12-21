import SlabInt

namespace Cube4Maximum

/-- The secant as a function of the squared offset lies below 2t−t³. -/
theorem slab_secant (u v t A B : ℝ) (hu : 0 < u) (hv : u < v)
    (ht : u ≤ t) (ht' : t ≤ v)
    (left : A+B*u^2 ≤ 10000*(2*u-u^3)) (right : A+B*v^2 ≤ 10000*(2*v-v^3)) :
    A+B*t^2 ≤ 10000*(2*t-t^3) := by
  have p := hu.trans_le ht
  have q := hu.trans hv
  apply le_of_mul_le_mul_left _ (show 0 < v^2-u^2 by nlinarith)
  have h : 0 ≤ (v-u)*(t-u)*(v-t)*(2+(u+v)*t+u*v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr ht))
      (sub_nonneg.mpr ht')) (by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left left (show 0 ≤ v^2-t^2 by nlinarith),
    mul_le_mul_of_nonneg_left right (show 0 ≤ t^2-u^2 by nlinarith)]

theorem chord_gap (u v A B l a d t g : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hlo : u ≤ t) (hhi : t ≤ v) (h₁ : 0 < u) (h₂ : u < v) (h₃ : v ≤ 1)
    (left : A+B*u^2 ≤ 10000*(2*u-u^3)) (right : A+B*v^2 ≤ 10000*(2*v-v^3))
    (hp : 12*g ≤ t*l*(8-4*t^2)+3*t^4+(4-l^2)*(A+B*t^2)/10000-(a-d)^2/10000) :
    (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-g) := by
  have h := slab_secant _ _ t A B h₁ h₂ hlo hhi left right
  have p : 0 ≤ 2*t-t^3 := by
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ 2-t^2 by nlinarith)]
  linarith only [hp, mul_le_mul_of_nonneg_left h (show 0 ≤ 4-l^2 by nlinarith),
    mul_nonneg (sq_nonneg (2-l)) p]

theorem slab_chord (l a d t g : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hlo : 23/100 ≤ t) (hhi : t ≤ 54/100)
    (hp : 12*g ≤ t*l*(8-4*t^2)+3*t^4+(4-l^2)*(3425+19886*t^2)/10000-(a-d)^2/10000) :
    (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-g) :=
  chord_gap _ _ 3425 19886 l a d t g hl hu hlo hhi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp

theorem slab_chord_upper (l a d t g : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hlo : 54/100 ≤ t) (hhi : t ≤ 82/100)
    (hp : 12*g ≤ t*l*(8-4*t^2)+3*t^4+(4-l^2)*(7952+4361*t^2)/10000-(a-d)^2/10000) :
    (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-g) :=
  chord_gap _ _ 7952 4361 l a d t g hl hu hlo hhi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp

#print axioms slab_chord_upper
#print axioms slab_secant
#print axioms slab_chord

open Filter Topology intervalIntegral
set_option maxHeartbeats 1500000

theorem slab_limit_upper (t : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (cu : Continuous (fun p : ℝ × ℝ × ℝ => U p.1 p.2.1 p.2.2))
    (bound : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c →
      0 < d → a^2+b^2+c^2+d^2=1 → (∫ z in (0:ℝ)..t, graphAt a b c d z) ≤ U a c d)
    (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hc : 0 < c) (hn : a^2+b^2+c^2+d^2=1) :
    (∫ z in (0:ℝ)..t, graphAt a b c d z) ≤ U a c d := by
  rcases hd.eq_or_lt with he|hp
  · subst d
    norm_num at hn
    have hb := hc.trans_le hbc
    have ha := hb.trans_le hab
    let q (e : ℝ) := Real.sqrt (1+e^2)
    have hq (e : ℝ) : 0 < q e := by unfold q; positivity
    have cq : Continuous q := by unfold q; fun_prop
    let f (e : ℝ) := ∫ z in (0:ℝ)..t, graphAt (a/q e) (b/q e) (c/q e) (e/q e) z
    have cf : Continuous f := by
      unfold f
      apply continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry graphAt
      apply Continuous.div
      · apply continuous_parametric_intervalIntegral_of_continuous'
        unfold Function.uncurry
        apply continuous_parametric_intervalIntegral_of_continuous'
        unfold Function.uncurry
        simp_rw [width_eq _ _ _ (div_pos ha (hq _)) (div_pos hb (hq _))]
        fun_prop (disch := intro x; first | exact (hq _).ne' | exact (div_pos hb (hq _)).ne')
      · exact continuous_const.mul (continuous_const.div (cq.comp continuous_fst) (fun e => (hq e.1).ne'))
      · intro e
        exact (mul_pos (by norm_num : (0:ℝ) < 8) (div_pos ha (hq e.1))).ne'
    let g (e : ℝ) := U (a/q e) (c/q e) (e/q e) - f e
    have cg : Continuous g :=
      (cu.comp (show Continuous (fun e => (a/q e,c/q e,e/q e)) by
        fun_prop (disch := intro x; exact (hq _).ne'))).sub cf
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

theorem slab_chord_closed (t : ℝ) (bound : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c →
    0 < d → a^2+b^2+c^2+d^2=1 → (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-
      (∫ z in (0:ℝ)..t, graphAt a b c d z)))
    (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hc : 0 < c) (hn : a^2+b^2+c^2+d^2=1) :
    (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-(∫ z in (0:ℝ)..t, graphAt a b c d z)) := by
  let U (a _c d : ℝ) := 4/3*t-2/3*t^3+t^4/4-(a-d)^2/120000
  have h := slab_limit_upper t U (by unfold U; fun_prop) (by
    intro A B C D ab bc cd hp n
    unfold U
    linarith only [bound A B C D ab bc cd hp n]) a b c d hab hbc hcd hd hc hn
  unfold U at h
  linarith only [h]

#print axioms slab_chord_closed
end Cube4Maximum
