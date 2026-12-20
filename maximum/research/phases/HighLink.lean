import HighPartition
import SlabVolume

namespace Cube4Maximum
open Filter Topology MeasureTheory intervalIntegral Subdivision
set_option maxHeartbeats 1200000

private theorem high_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (ht : 0 < t)
    (h11 : a-b+c+d > t ∨ a+b-c-d < t) (hs : t < a+b+c+d)
    (hh : 90*(a^2+b^2+c^2+d^2) ≤ 100*t^2)
    (hg : t^2 ≤ a^2+b^2+c^2+d^2) :
    let S := a^2+b^2+c^2+d^2
    96*(S-t^2)+c^2 ≤ 192*S*(1-(∫ z in (0:ℝ)..t, graphAt a b c d z)) := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  simp only [sq] at hh hg
  rcases highPartition (row a b c d t) hab hbc hcd hd.le ht.le ne
      (sub_nonneg.mpr hh) (sub_nonneg.mpr hg) with h|h|h
  · rw [slab_total _ _ _ _ _ ha hb hc hd] at h
    let V := ∫ z in (0:ℝ)..t, graphAt a b c d z
    let S := a*a+b*b+c*c+d*d
    change 0 ≤ S*(192*a*b*c*d*(1-V)) - a*b*c*d*(96*(S-t*t)+c*c) at h
    dsimp only
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d)
    simp only [sq]
    unfold S V at h
    linarith only [h]
  all_goals
    first | unfold highPair at h | unfold highEmpty at h
    simp only [List.map_cons,List.map_nil,InCone] at h
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs',_,⟨u,hu,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := h
    have hA := congrFun ex 0
    have hB := congrFun ex 1
    have hC := congrFun ex 2
    have hD := congrFun ex 3
    have hT := congrFun ex 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
    rcases h11 with hl|hl <;> linarith

/-- Move the offset and the last coordinate together to keep the lower
edge of the certified interval and the strict chamber inequalities. -/
theorem high_strict (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (hn : a^2+b^2+c^2+d^2=1) (ht : 0 < t)
    (hl : 9/10 ≤ t^2) (hu : t^2 < 1) (h11 : a-b+c+d > t ∨ a+b-c-d < t) :
    slabAt ![a,b,c,d] t < (1+t^2)/2 := by
  have hb := hc.trans_le hbc
  have hs : t < a+b+c+d := by
    nlinarith [mul_nonneg (hb.trans_le hab).le hb.le, mul_nonneg hc.le hd,
      mul_nonneg (add_nonneg (hb.trans_le hab).le hb.le) (add_nonneg hc.le hd)]
  let S (e : ℝ) := a^2+b^2+c^2+(max d e)^2
  let f (e : ℝ) := ∫ z in (0:ℝ)..(t+e), graphAt a b c (max d e) z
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
  let g (e : ℝ) := 192*S e*(1-f e)-(96*(S e-(t+e)^2)+c^2)
  have h : 0 ≤ g 0 := by
    have cg : Continuous g := by unfold g S; fun_prop
    apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    have hu' : t < 1 := by nlinarith
    obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ e : ℝ, 0 < e → e < δ →
        a-b+c+d > t+e ∨ a+b-c-d < t+e) := by
      rcases h11 with h|h
      · exact ⟨a-b+c+d-t, by linarith, fun e _ he => Or.inl (by linarith)⟩
      · exact ⟨1, by norm_num, fun e he _ => Or.inr (by linarith)⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hu')),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hs)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with e he hec heu hes hed
    change 0 < e at he
    change e < c at hec
    change e < 1-t at heu
    change e < a+b+c+d-t at hes
    have md := le_max_left d e
    have ms : d^2 ≤ (max d e)^2 := by gcongr
    have mu : (max d e)^2 ≤ d^2+e^2 := by rcases max_choice d e with h|h <;> rw [h] <;> nlinarith
    apply sub_nonneg.mpr
    exact high_positive a b c (max d e) (t+e) hab hbc (max_le hcd hec.le)
      (he.trans_le (le_max_right _ _)) (by positivity)
      (by rcases hδ' e he hed with h|h
          · left; linarith
          · right; linarith)
      (by linarith) (by nlinarith [mul_pos ht he]) (by nlinarith)
  simp only [g,S,f,add_zero,max_eq_left hd,hn] at h
  have nx : unitNormal ![a,b,c,d] := by simpa [unitNormal,Fin.sum_univ_four] using hn
  have eq : slabAt ![a,b,c,d] t = ∫ z in (0:ℝ)..t, graphAt a b c d z := by
    apply integral_congr
    intro z _
    rw [volumeAt_graph _ _ nx, mag_of_sorted ![a,b,c,d] hab hbc hcd hd]
    rfl
  rw [eq]
  nlinarith [sq_pos_of_pos hc]

#print axioms high_strict
end Cube4Maximum
