import RestBound
import RestPartition
import Formula

namespace Cube4Maximum.RestMin
open Subdivision Filter Topology intervalIntegral
set_option maxHeartbeats 1600000

private theorem positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (hn : a^2+b^2+c^2+d^2=1) (ht : 16/25 ≤ t) (hu : t ≤ 1) :
    lower a b c d t ≤ graphAt a b c d t := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have hp : 0 < t := by linarith
  have nn : row a b c d t ≠ zero := fun h => hp.ne' (congrFun h 4)
  have S : barS (row a b c d t) = 1 := by simpa [barS,row,pow_two] using hn
  have hh : 0 ≤ restH (row a b c d t) 4096 := by
    rw [restH,S]
    norm_num [row]
    nlinarith
  have hg : 0 ≤ restG (row a b c d t) 10000 := by
    rw [restG,S]
    norm_num [row]
    nlinarith
  rcases restPartition _ hab hbc hcd hd.le hp.le nn hh hg with h|h|h
  · rw [graph_total _ _ _ _ _ ha hb hc hd] at h
    exact from_goal _ _ _ _ _ _ hn (by positivity) hp hu h
  all_goals
    first | unfold restAxis at h | unfold restEmpty at h
    simp only [List.map_cons,List.map_nil,InCone] at h
    obtain ⟨p,hp',_,⟨q,hq,_,⟨r,hr,_,⟨s,hs,_,⟨u,hu',_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := h
    have hA := congrFun ex 0
    have hB := congrFun ex 1
    have hC := congrFun ex 2
    have hD := congrFun ex 3
    have hT := congrFun ex 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
  · have h0 : ¬a < b+c+d+t := by linarith
    have e : graphAt a b c d t = 1/a := by
      calc
        _ = (∫ _z in (-1:ℝ)..1, ∫ _y in (-1:ℝ)..1, ∫ _x in (-1:ℝ)..1, (1:ℝ))/(8*a) := by
          unfold graphAt width
          congr 1
          apply integral_congr
          intro z hz
          apply integral_congr
          intro y hy
          apply integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx hy hz
          apply ite_eq_left
          rw [abs_le]
          have bound (w u : ℝ) (hw : 0 ≤ w) (h : u ∈ Set.Icc (-1:ℝ) 1) :
              -w ≤ w*u ∧ w*u ≤ w := by constructor <;> nlinarith [h.1,h.2]
          constructor <;> linarith [bound b x hb.le hx,bound c y hc.le hy,bound d z hd.le hz]
        _ = _ := by simp only [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring
    rw [e]
    apply min_le_of_left_le
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h : Real.sqrt 2 ≤ 3/2 := by nlinarith
    apply le_trans _ (show 1 ≤ 1/a from (le_div_iff₀ ha).mpr (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]))
    unfold pair
    nlinarith [mul_pos ha hb,sq_nonneg d]
  · have le : a+b+c+d ≤ 1 := by linarith
    nlinarith [mul_pos ha hb,mul_pos ha hc,mul_pos ha hd,mul_pos hb hc,mul_pos hb hd,mul_pos hc hd]

theorem closed (t : ℝ) (ht : 16/25 ≤ t) (hu : t ≤ 1)
    (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hc : 0 < c) (hn : a^2+b^2+c^2+d^2=1) :
    lower a b c d t ≤ graphAt a b c d t := by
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
    let g (e : ℝ) := f e - lower (a/q e) (b/q e) (c/q e) (e/q e) t
    have cg : Continuous g := by unfold g lower; fun_prop (disch := intro x; first | exact (hq _).ne' | exact (div_pos hb (hq _)).ne')
    suffices 0 ≤ g 0 by simpa [g,f,q,sub_nonneg] using this
    apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)]
      with e he hec
    change 0 < e at he
    change e < c at hec
    refine sub_nonneg.mpr (positive _ _ _ _ t (div_le_div_of_nonneg_right hab (hq e).le)
      (div_le_div_of_nonneg_right hbc (hq e).le)
      (div_le_div_of_nonneg_right hec.le (hq e).le) (div_pos he (hq e)) ?_ ht hu)
    simp only [div_pow, ← add_div, hn, show q e ^ 2 = 1+e^2 from Real.sq_sqrt (by positivity)]
    exact div_self (by positivity)
  · exact positive a b c d t hab hbc hcd hp hn ht hu

#print axioms closed
end Cube4Maximum.RestMin
