import Minimum
namespace Cube4Maximum
open Subdivision Filter Topology
set_option maxHeartbeats 1800000

private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord1 {R : Type} (a b c d t : R) : row a b c d t 1 = b := rfl
private theorem coord2 {R : Type} (a b c d t : R) : row a b c d t 2 = c := rfl
private theorem coord3 {R : Type} (a b c d t : R) : row a b c d t 3 = d := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

private theorem empty_le (x : Point ℝ) (hx : InCone (emptyRays.map liftI) x) :
    x 0 ≤ x 4 := by
  simp only [emptyRays,List.map_cons,List.map_nil,InCone] at hx
  rcases hx with ⟨a,ha,_,⟨b,hb,_,⟨c,hc,_,⟨d,hd,_,⟨e,he,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  simp only [add,scale,zero,liftI,coord0,coord4]
  norm_num
  linarith

private theorem formula8 (x : Point ℝ) :
    num ((allSigns.take 8).map liftI) x x x x =
      48*x 4*x 1*x 2*x 3 := by
  simp only [allSigns,List.take,List.map_cons,List.map_nil,num,term,wall,liftI,
    coord0,coord1,coord2,coord3]
  norm_num
  ring

private theorem formula4 (x : Point ℝ) :
    num ((allSigns.take 4).map liftI) x x x x =
      24*x 4*(x 0+x 1-x 4)*x 2*x 3 := by
  simp only [allSigns,List.take,List.map_cons,List.map_nil,num,term,wall,liftI,
    coord0,coord1,coord2,coord3]
  norm_num
  ring


-- Closed alternatives. Cancelling before taking the limit preserves
-- information on every coordinate face.
private def margin (a b t v : ℝ) :=
  max (a*v-1) (max (2*a*b*v-(a+b-t)) (100000000*t*v-41421357))

private theorem margin_pos (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (hn : a^2+b^2+c^2+d^2=1) :
    0 ≤ margin a b (Real.sqrt 2-1) (graphAt a b c d (Real.sqrt 2-1)) := by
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

  have key := minPartition x hab hbc hcd hd.le ht.le ne h
  have f : total (allSigns.map liftI) x = t*(48*a*b*c*d*graphAt a b c d t) :=
    graph_total a b c d t ha hb hc hd
  unfold margin
  rw [le_max_iff,le_max_iff]
  rcases key with k | k | k | k
  · left
    rw [formula8] at k
    change total _ x = 48*t*b*c*d at k
    apply le_of_mul_le_mul_left _ (show 0 < 48*t*b*c*d by positivity)
    change _ ≤ _ * (a*graphAt a b c d t - 1)
    linarith only [f,k]
  · right; left
    rw [formula4] at k
    change total _ x = 24*t*(a+b-t)*c*d at k
    apply le_of_mul_le_mul_left _ (show 0 < 24*t*c*d by positivity)
    change _ ≤ _ * (2*a*b*graphAt a b c d t - (a+b-t))
    linarith only [f,k]
  · right; right
    change 48*41421357*a*b*c*d ≤ 100000000*total _ x at k
    apply le_of_mul_le_mul_left _ (show 0 < 48*a*b*c*d by positivity)
    change _ ≤ _ * (100000000*t*graphAt a b c d t-41421357)
    linarith only [f,k]
  · have he : a ≤ t := empty_le x k
    have sm (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ a) : v^2 ≤ (42/100:ℝ)^2 :=
      pow_le_pow_left₀ hv (by unfold t at he; linarith) 2
    linarith [sm a ha.le le_rfl,sm b hb.le hab,sm c hc.le (hbc.trans hab),
      sm d hd.le (hcd.trans (hbc.trans hab))]

private theorem margin_closed (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) :
    0 ≤ margin a b (Real.sqrt 2-1) (graphAt a b c d (Real.sqrt 2-1)) := by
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
  have cf : ContinuousAt (fun v : Quad × ℝ => margin v.1.1 v.1.2.1 v.2
      (graphAt v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2 v.2)) ((a,b,c,d),t) := by
    unfold margin
    fun_prop
  rw [← p0] at cf
  have lim := (cf.comp cp).continuousWithinAt (s := Set.Ioi 0)
  rw [ContinuousWithinAt,Function.comp_apply,p0] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  have re : 0 < r e := by unfold r; positivity
  have hs : (r e)^2 = (a+e)^2+(b+e)^2+(c+e)^2+(d+e)^2 := Real.sq_sqrt (by positivity)
  apply margin_pos ((a+e)/r e) ((b+e)/r e) ((c+e)/r e) ((d+e)/r e)
    (div_le_div_of_nonneg_right (by linarith only [hab]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hbc]) re.le)
    (div_le_div_of_nonneg_right (by linarith only [hcd]) re.le) (by positivity)
  field_simp
  linarith only [hs]


private theorem pair_value (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ Real.sqrt 2-1) :
    graphAt (Real.sqrt 2/2) (Real.sqrt 2/2) 0 0 t = Real.sqrt 2-t := by
  let q := Real.sqrt 2/2
  have hq : 0 < q := by unfold q; positivity
  have hs : q^2 = 1/2 := by unfold q; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hw : width q q (-t) = (2*q-t)/q := by
    rw [width_eq _ _ _ hq hq, max_eq_left (by unfold q; linarith),
      max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  change graphAt q q 0 0 t = _
  simp only [graphAt,zero_mul,add_zero,hw,intervalIntegral.integral_const,smul_eq_mul]
  rw [show Real.sqrt 2 = 2*q by unfold q; ring]
  field_simp
  rw [hs]
  ring

theorem ordered_min_iff (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1)
    (ht : 0 ≤ t) (hu : t ≤ Real.sqrt 2-1) :
    graphAt a b c d t = 1 ↔ (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (t=Real.sqrt 2-1 ∧ a=Real.sqrt 2/2 ∧ b=Real.sqrt 2/2 ∧ c=0 ∧ d=0) := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have hc := hd.trans hcd
  have hb := hc.trans hbc
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by linarith, show b = 0 by linarith,
        show c = 0 by linarith,show d = 0 by linarith] at hn
    norm_num at hn
  constructor
  · intro e
    have f := graphAt_mono a b c d t _ ha hb hc hd hbc hcd ht hu
    rw [e] at f
    have eq := f.antisymm (endpoint_min _ _ _ _ hab hbc hcd hd hn)
    have m := margin_closed _ _ _ _ hab hbc hcd hd hn
    rw [eq,margin,le_max_iff,le_max_iff] at m
    rcases m with h | h | h
    · left
      have z : b^2+c^2+d^2 ≤ 0 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d],
        by nlinarith [sq_nonneg c,sq_nonneg d],by nlinarith [sq_nonneg b,sq_nonneg d],
        by nlinarith [sq_nonneg b,sq_nonneg c]⟩
    · right
      have h1 : 1 ≤ a+b := by
        nlinarith [mul_le_mul hbc (hbc.trans hab) hc hb,
          mul_le_mul (hcd.trans hbc) (hcd.trans (hbc.trans hab)) hd hb]
      have h2 : a+b ≤ Real.sqrt 2 := by
        nlinarith [sq_nonneg (a-b),sq_nonneg c,sq_nonneg d]
      have h3 : a+b = Real.sqrt 2 := by
        by_contra hne
        have pos := mul_pos (sub_pos.mpr (h2.lt_of_ne hne))
          (show 0 < Real.sqrt 2+a+b-2 by nlinarith)
        nlinarith only [pos,h,sq,sq_nonneg (a-b)]
      have h4 : (a-b)^2+2*c^2+2*d^2=0 := by
        nlinarith only [hn,sq,congrArg (fun v : ℝ => v^2) h3]
      have ab : a=b := by nlinarith only [h4,sq_nonneg c,sq_nonneg d]
      have cz : c=0 := by nlinarith only [h4,sq_nonneg (a-b),sq_nonneg d]
      have dz : d=0 := by nlinarith only [h4,sq_nonneg (a-b),sq_nonneg c]
      have av : a=Real.sqrt 2/2 := by linarith only [ab,h3]
      have bv : b=Real.sqrt 2/2 := by linarith only [ab,h3]
      rw [av,bv,cz,dz,pair_value t ht hu] at e
      exact ⟨by linarith,av,bv,cz,dz⟩
    · nlinarith
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩)
    · have ht1 : t ≤ 1 := by nlinarith
      norm_num [graphAt,width,intervalIntegral.integral_const,abs_of_nonneg ht,ht1]
    · rw [pair_value _ ht hu]
      ring

#print axioms ordered_min_iff
end Cube4Maximum
