import Exclusion
namespace Cube4Maximum
set_option maxHeartbeats 800000
open Filter Topology

-- Strict exclusion persists at the limit since the lower chamber wall
-- lies strictly above the offset when the last coordinate vanishes.
theorem zero_limit (f : ℝ × ℝ × ℝ × ℝ → ℝ)
    (agrees : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      f (a,b,c,d) = signedValue a b c d)
    (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2+(0:ℝ)^2 = 1)
    (hf : ContinuousAt f (a,b,c,0)) : f (a,b,c,0) ≤ 120778/100000 := by
  have ha : 0 < a := by nlinarith
  have hb := hc.trans hbc
  have gap : 27/100 < a+b-c := by
    by_contra! h
    have sm (x : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) : x^2 ≤ (27/100:ℝ)^2 :=
      pow_le_pow_left₀ hx (by linarith) 2
    linarith [sm a ha.le le_rfl,sm b hb hab,sm c hc (hbc.trans hab)]
  let r := fun e : ℝ => Real.sqrt ((a+e)^2+(b+e)^2+(c+e)^2+e^2)
  have r0 : r 0 = 1 := by simp [r,show a^2+b^2+c^2 = 1 by linarith]
  let p := fun e : ℝ => ((a+e)/r e,(b+e)/r e,(c+e)/r e,e/r e)
  have p0 : p 0 = (a,b,c,0) := by simp [p,r0]
  have cr : Continuous r := by unfold r; fun_prop
  have nr : r 0 ≠ 0 := by rw [r0]; norm_num
  have cp : ContinuousAt p 0 := by unfold p; fun_prop (disch := assumption)
  have cf : ContinuousAt (fun e => f (p e)) 0 := by
    apply ContinuousAt.comp (f := p)
    · rwa [p0]
    exact cp
  by_contra! high
  rw [← p0] at high
  have above : ∀ᶠ e in 𝓝[>] (0:ℝ), 120778/100000 < f (p e) :=
    (cf.eventually (lt_mem_nhds high)).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ e in 𝓝[>] (0:ℝ), r e < (a+b-c)*100/27 :=
    (cr.continuousAt.eventually (gt_mem_nhds (show r 0 < (a+b-c)*100/27 by
      rw [r0]; linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,he,hf',hr⟩ := ((eventually_mem_nhdsWithin.and (above.and below))).exists
  change 0 < e at he
  have re : 0 < r e := by unfold r; positivity
  have sq : (r e)^2 = (a+e)^2+(b+e)^2+(c+e)^2+e^2 := Real.sq_sqrt (by positivity)
  have norm : ((a+e)/r e)^2+((b+e)/r e)^2+((c+e)/r e)^2+(e/r e)^2 = 1 := by
    field_simp
    linarith
  unfold p at hf'
  rw [agrees _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)] at hf'
  have bad := (exclusion ((a+e)/r e) ((b+e)/r e) ((c+e)/r e) (e/r e) (div_le_div_of_nonneg_right (by linarith only [hab,hbc,hc]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hab,hbc,hc]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hab,hbc,hc]) re.le) (by positivity) norm hf').1
  field_simp at bad
  linarith

#print axioms zero_limit
end Cube4Maximum
