import SlabMinPartition

namespace Cube4Maximum
open Filter Topology MeasureTheory intervalIntegral Subdivision
set_option maxHeartbeats 1200000

private theorem min_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (ht : 0 < t) (h0 : a < b+c+d+t)
    (h11 : a-b+c+d > t ∨ a+b-c-d < t) (hs : t < a+b+c+d)
    (hh : 100000000*t^2 ≤ 68629151*(a^2+b^2+c^2+d^2))
    (hg : 68629150*(a^2+b^2+c^2+d^2) ≤ 100000000*t^2) :
    82842720/100000000 ≤ ∫ z in (0:ℝ)..t, graphAt a b c d z := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  simp only [sq] at hh hg
  rcases slabMinPartition (row a b c d t) hab hbc hcd hd.le ht.le ne
      (sub_nonneg.mpr hh) (sub_nonneg.mpr hg) with h|h|h|h
  · rw [slab_total _ _ _ _ _ ha hb hc hd] at h
    let V := ∫ z in (0:ℝ)..t, graphAt a b c d z
    change 0 ≤ (192*17157280)*(a*b*c*d) - 100000000*(192*a*b*c*d*(1-V)) at h
    change _ ≤ V
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d)
    linarith only [h]
  all_goals
    first | unfold slabMinAxis at h | unfold slabMinPair at h | unfold slabMinEmpty at h
    simp only [List.map_cons,List.map_nil,InCone] at h
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs',_,⟨u,hu,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := h
    have hA := congrFun ex 0
    have hB := congrFun ex 1
    have hC := congrFun ex 2
    have hD := congrFun ex 3
    have hT := congrFun ex 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
    rcases h11 with hl|hl <;> linarith

/-- Away from the axis and pair cones, the rational lower bound survives
passage to zero coordinates by raising the last two coordinates together. -/
theorem min_strict (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (ht : t=2*(Real.sqrt 2-1))
    (h0 : a < b+c+d+t) (h11 : a-b+c+d > t ∨ a+b-c-d < t) :
    t < ∫ z in (0:ℝ)..t, graphAt a b c d z := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have lo : 14142135623/10000000000 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hi : Real.sqrt 2 < 14142135624/10000000000 := by nlinarith
  have ht' : 0 < t := by linarith
  have ts : t^2 = 12 - 8*Real.sqrt 2 := by rw [ht]; nlinarith
  have hb : 0 < b := by
    by_contra! h
    have eb : b = 0 := by linarith
    have ec : c = 0 := by linarith
    have ed : d = 0 := by linarith
    rw [eb,ec,ed] at hn
    nlinarith
  have hs : t < a+b+c+d := by
    nlinarith [mul_nonneg (hb.trans_le hab).le hb.le, sq_nonneg c, sq_nonneg d,
      mul_nonneg (hd.trans hcd) hd, mul_nonneg (add_nonneg (hb.trans_le hab).le hb.le)
        (add_nonneg (hd.trans hcd) hd)]
  let S (e : ℝ) := a^2+b^2+(max c e)^2+(max d e)^2
  let f (e : ℝ) := ∫ z in (0:ℝ)..t, graphAt a b (max c e) (max d e) z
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
  have cs : Continuous S := by unfold S; fun_prop
  have s0 : S 0 = 1 := by simp only [S,max_eq_left hd,max_eq_left (hd.trans hcd),hn]
  have h : 82842720/100000000 ≤ f 0 := by
    apply ge_of_tendsto (cf.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    have hh : 100000000*t^2/68629151 < S 0 := by rw [s0]; linarith
    have hg : S 0 < 100000000*t^2/68629150 := by rw [s0]; linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds (cs.continuousAt.eventually (lt_mem_nhds hh)),
      mem_nhdsWithin_of_mem_nhds (cs.continuousAt.eventually (gt_mem_nhds hg))]
      with e he heb eh eg
    change 0 < e at he
    change e < b at heb
    change 100000000*t^2/68629151 < S e at eh
    change S e < 100000000*t^2/68629150 at eg
    have mc := le_max_left c e
    have md := le_max_left d e
    unfold S at eh eg
    exact min_positive a b (max c e) (max d e) t hab (max_le hbc heb.le)
      (max_le_max hcd le_rfl) (he.trans_le (le_max_right _ _)) ht' (by linarith)
      (by rcases h11 with hl|hl <;> first | left; linarith | right; linarith)
      (by linarith) (by linarith) (by linarith)
  simp only [f,max_eq_left hd,max_eq_left (hd.trans hcd)] at h
  exact lt_of_lt_of_le (by linarith) h

#print axioms min_strict
end Cube4Maximum
