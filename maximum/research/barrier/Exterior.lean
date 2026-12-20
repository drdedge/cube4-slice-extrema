import BarrierPartition
import Trial
import Start
import Formula
import Joint
namespace Cube4Maximum
open Subdivision Filter Topology
set_option maxHeartbeats 1000000

private theorem from_barrier (t y z : ℝ) (hz : 0 < z)
    (h : let H := 1-13*(t*t)
         let K := 13-6*H
         0 ≤ (K*(416-169*H)-864*(H*H))*z-26*K*(t*(48*z*y))) :
    t*y ≤ IntervalA.barrier t := by
  let H := 1-13*(t*t)
  let K := 13-6*H
  have hk : 0 < K := by unfold K H; nlinarith
  have he : 1248*K*IntervalA.barrier t = K*(416-169*H)-864*(H*H) := by
    unfold IntervalA.barrier
    dsimp only
    rw [show 1/13-t^2 = H/13 by unfold H; ring, show 1-6*(H/13) = K/13 by unfold K; ring]
    field_simp
    ring
  change 0 ≤ (K*(416-169*H)-864*(H*H))*z-26*K*(t*(48*z*y)) at h
  rw [← he] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1248*K*z by positivity)
  linarith only [h]

private theorem extend_zero (t : ℝ) (hl : 129/500 ≤ t) (hu : 13*t^2 < 1)
    (pos : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 < d →
      a^2+b^2+c^2+d^2=1 → t ≤ a+b-c-d → t*graphAt a b c d t ≤ IntervalA.barrier t)
    (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2+(0:ℝ)^2=1) : t*graphAt a b c 0 t ≤ IntervalA.barrier t := by
  have ht : 0 < t := by linarith
  have ht1 : t < 1 := by nlinarith
  have gap : t < a+b-c := by
    by_contra! h
    have sm (x : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) : x^2 ≤ t^2 :=
      pow_le_pow_left₀ hx (by linarith) 2
    linarith [sm a (by linarith) le_rfl,sm b (by linarith) hab,sm c hc (hbc.trans hab)]
  let r := fun e : ℝ => Real.sqrt ((a+e)^2+(b+e)^2+(c+e)^2+e^2)
  have r0 : r 0 = 1 := by simp [r,show a^2+b^2+c^2=1 by linarith]
  let p := fun e : ℝ => (((a+e)/r e,(b+e)/r e,(c+e)/r e,e/r e),t)
  have p0 : p 0 = ((a,b,c,0),t) := by simp [p,r0]
  have cr : Continuous r := by unfold r; fun_prop
  have nr : r 0 ≠ 0 := by rw [r0]; norm_num
  have cp : ContinuousAt p 0 := by unfold p; fun_prop (disch := assumption)
  have h := graphAt_joint a b c 0 t hab hbc hc le_rfl hn ht ht1
  rw [← p0] at h
  have lim := (h.comp cp).continuousWithinAt (s := Set.Ioi 0)
  rw [ContinuousWithinAt,Function.comp_apply,p0] at lim
  apply le_of_tendsto (lim.const_mul t)
  have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), t*r e < a+b-c :=
    (((continuous_const.mul cr).continuousAt).eventually
      (gt_mem_nhds (show t*r 0 < a+b-c by simpa [r0]))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ev] with e he he'
  change 0 < e at he
  have re : 0 < r e := by unfold r; positivity
  have hs : (r e)^2 = (a+e)^2+(b+e)^2+(c+e)^2+e^2 := Real.sq_sqrt (by positivity)
  apply pos ((a+e)/r e) ((b+e)/r e) ((c+e)/r e) (e/r e)
    (div_le_div_of_nonneg_right (by linarith only [hab]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hbc]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hc]) re.le) (by positivity)
  · field_simp
    linarith only [hs]
  · field_simp
    linarith only [he']

private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

private theorem empty_le (x : Point ℝ) (hx : InCone (emptyRays.map liftI) x) :
    x 0 ≤ x 4 := by
  simp only [emptyRays,List.map_cons,List.map_nil,InCone] at hx
  rcases hx with ⟨a,ha,_,⟨b,hb,_,⟨c,hc,_,⟨d,hd,_,⟨e,he,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  simp only [add,scale,zero,liftI,coord0,coord4]
  norm_num
  linarith


private theorem exterior_pos (a b c d t : ℝ) (hl : 129/500 ≤ t) (hu : 13*t^2 < 1)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 < d)
    (hn : a^2+b^2+c^2+d^2=1) (hout : ¬(a+b-c-d < t ∧ t < -a+b+c+d)) :
    t * graphAt a b c d t ≤ IntervalA.barrier t := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ht : 0 ≤ t := by linarith
  let x := row a b c d t
  have he : barS x = 1 := by
    change a*a+b*b+c*c+d*d=1
    linarith
  have hh : 0 ≤ barH x := by
    rw [barH,he]
    change 0 ≤ 1-13*(t*t)
    linarith
  have hg : 0 ≤ barG x := by
    rw [barG,barH,he]
    change 0 ≤ 3367*1-25000*(1-13*(t*t))
    nlinarith only [hl]
  have ne : x ≠ zero := fun h => hd.ne' (congrFun h 3)
  rcases barrierPartition x hab hbc hcd hd.le ht ne hh hg with hi | ok | empty
  · exact False.elim (hout hi)
  · unfold barP barB barK barH at ok
    rw [he,mul_one,mul_one] at ok
    rw [show total (allSigns.map liftI) x = t*(48*(a*b*c*d)*graphAt a b c d t) by
      unfold x; rw [graph_total a b c d t ha hb hc hd]; ring] at ok
    apply from_barrier t _ (a*b*c*d) (by positivity)
    simp only [mul_one] at ok
    exact ok
  · have le : a ≤ t := empty_le x empty
    have sm (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ a) : v^2 ≤ t^2 :=
      pow_le_pow_left₀ hv (hv'.trans le) 2
    linarith [sm a ha.le le_rfl,sm b hb.le hab,sm c hc.le (hbc.trans hab),
      sm d hd.le (hcd.trans (hbc.trans hab))]

theorem exterior (a b c d t : ℝ) (hl : 129/500 ≤ t) (hu : 13*t^2 < 1)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hn : a^2+b^2+c^2+d^2=1) (hout : ¬(a+b-c-d < t ∧ t < -a+b+c+d)) :
    t * graphAt a b c d t ≤ IntervalA.barrier t := by
  rcases hd.eq_or_lt with h | h
  · subst d
    exact extend_zero t hl hu (fun A B C D ab bc cd dp n l =>
      exterior_pos A B C D t hl hu ab bc cd dp n (fun e => (not_lt_of_ge l) e.1))
      a b c hab hbc hcd hn
  exact exterior_pos a b c d t hl hu hab hbc hcd h hn hout

#print axioms exterior
end Cube4Maximum
