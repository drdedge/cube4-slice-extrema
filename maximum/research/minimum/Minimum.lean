import MinPartition
import Traps
import Joint
import Sliding
import Formula
import Geometry
namespace Cube4Maximum
open Subdivision Filter Topology
set_option maxHeartbeats 1000000

theorem endpoint_positive (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (hn : a^2+b^2+c^2+d^2=1) :
    1 ≤ graphAt a b c d (Real.sqrt 2-1) := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have lo : (14142135623:ℝ)/10000000000 < Real.sqrt 2 := by nlinarith
  have hi : Real.sqrt 2 < (141421356238:ℝ)/100000000000 := by nlinarith
  let t := Real.sqrt 2-1
  have ht : 0 < t := by unfold t; linarith
  let x := row a b c d t
  have h : minFeasible x := by
    have norm : a*a+b*b+c*c+d*d=1 := by linarith
    change 0 ≤ 10000000000*t*t-1715728752*(a*a+b*b+c*c+d*d) ∧
      10000000000*t*t-1715728754*(a*a+b*b+c*c+d*d) ≤ 0
    rw [norm]
    unfold t
    constructor <;> linarith
  have ne : x ≠ zero := fun e => hd.ne' (congrFun e 3)
  have key := resolve_traps x hab hbc hcd hd.le hn rfl
    (minPartition x hab hbc hcd hd.le ht.le ne h)
  change 48*t*a*b*c*d ≤ total (allSigns.map liftI) (row a b c d t) at key
  rw [graph_total a b c d t ha hb hc hd] at key
  apply le_of_mul_le_mul_left _ (show 0 < t*(48*a*b*c*d) by positivity)
  linarith

theorem endpoint_min (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) :
    1 ≤ graphAt a b c d (Real.sqrt 2-1) := by
  let t := Real.sqrt 2-1
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have ht : 0 < t := by unfold t; nlinarith
  have ht1 : t < 1 := by unfold t; nlinarith
  let r := fun e : ℝ => Real.sqrt ((a+e)^2+(b+e)^2+(c+e)^2+(d+e)^2)
  have r0 : r 0 = 1 := by simp [r,hn]
  let p := fun e : ℝ => (((a+e)/r e,(b+e)/r e,(c+e)/r e,(d+e)/r e),t)
  have p0 : p 0 = ((a,b,c,d),t) := by simp [p,r0]
  have cr : Continuous r := by unfold r; fun_prop
  have nr : r 0 ≠ 0 := by rw [r0]; norm_num
  have cp : ContinuousAt p 0 := by unfold p; fun_prop (disch := assumption)
  have h := graphAt_joint a b c d t hab hbc hcd hd hn ht ht1
  rw [← p0] at h
  have lim := (h.comp cp).continuousWithinAt (s := Set.Ioi 0)
  rw [ContinuousWithinAt,Function.comp_apply,p0] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  have re : 0 < r e := by unfold r; positivity
  have hs : (r e)^2 = (a+e)^2+(b+e)^2+(c+e)^2+(d+e)^2 := Real.sq_sqrt (by positivity)
  apply endpoint_positive ((a+e)/r e) ((b+e)/r e) ((c+e)/r e) ((d+e)/r e)
    (div_le_div_of_nonneg_right (by linarith only [hab]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hbc]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hcd]) re.le) (by positivity)
  field_simp
  linarith only [hs]

theorem minimum_first_interval (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ Real.sqrt 2-1) :
    (∃ x : Vector4, unitNormal x ∧ volumeAt x t = 1) ∧
    ∀ x : Vector4, unitNormal x → 1 ≤ volumeAt x t := by
  constructor
  · let v : Vector4 := fun i => if i = 0 then 1 else 0
    have hv : unitNormal v := by norm_num [unitNormal,v,Fin.sum_univ_four]
    have mv : mag v = v := mag_of_sorted v (by norm_num [v]) le_rfl le_rfl le_rfl
    refine ⟨v,hv,?_⟩
    rw [volumeAt_graph v t hv,mv]
    change graphAt 1 0 0 0 t = 1
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have ht1 : t ≤ 1 := by nlinarith
    norm_num [graphAt,width,intervalIntegral.integral_const,abs_of_nonneg ht,ht1]
  intro x hx
  rw [volumeAt_graph x t hx]
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have hc := hd.trans hcd
  have hb := hc.trans hbc
  have ha : 0 < mag x 0 := by
    by_contra! h
    rw [show mag x 0 = 0 by linarith,show mag x 1 = 0 by linarith,
        show mag x 2 = 0 by linarith,show mag x 3 = 0 by linarith] at hn
    norm_num at hn
  exact (endpoint_min _ _ _ _ hab hbc hcd hd hn).trans
    (graphAt_mono _ _ _ _ _ _ ha hb hc hd hbc hcd ht hu)

#print axioms minimum_first_interval
end Cube4Maximum
