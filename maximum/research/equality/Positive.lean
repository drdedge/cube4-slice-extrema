import Inside
import StrictPartition

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 1200000

private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

private theorem empty_le (x : Point ℝ) (hx : InCone (emptyRays.map liftI) x) :
    x 0 ≤ x 4 := by
  simp only [emptyRays,List.map_cons,List.map_nil,InCone] at hx
  rcases hx with ⟨a,ha,_,⟨b,hb,_,⟨c,hc,_,⟨d,hd,_,⟨e,he,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  simp only [add,scale,zero,liftI,coord0,coord4]
  norm_num
  linarith


theorem ordered_max_positive (a b c d : ℝ) (hx : (a,b,c,d) ∈ orderedSphere)
    (he : graphAt a b c d (1 / Real.sqrt 13) = Real.sqrt 13 / 3) (hd : 0 < d) :
    a = 2 / Real.sqrt 13 ∧ b = 2 / Real.sqrt 13 ∧ c = 2 / Real.sqrt 13 ∧
    d = 1 / Real.sqrt 13 := by
  have hout := no_inside_max a b c d hx he
  let t := 1 / Real.sqrt 13
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = 1/13 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13),one_pow]
  change graphAt a b c d t = _ at he
  change b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d ∧ a^2+b^2+c^2+d^2=1 at hx
  obtain ⟨hab,hbc,hcd,_,hn⟩ := hx
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  let x := row a b c d t
  have hs : barS x = 1 := by
    change a*a+b*b+c*c+d*d=1
    linarith
  have hh : barH x = 0 := by
    rw [barH,hs]
    change 1-13*(t*t) = 0
    linarith
  have ne : x ≠ zero := fun h => hd.ne' (congrFun h 3)
  rcases strictPartition x hab hbc hcd hd.le ht.le ne hh with hi | ok | empty
  · exact False.elim (hout hi)
  · have tot : total (allSigns.map liftI) x = 16*(x 0*x 1*x 2*x 3) := by
      unfold x
      rw [graph_total a b c d t ha hb hc hd,he]
      change _ = 16*(a*b*c*d)
      unfold t
      field_simp
      ring
    unfold strictP at ok
    rw [tot,sub_self,zero_mul,mul_zero,zero_sub,neg_nonneg] at ok
    have p : 0 < x 0*x 1*x 2*x 3 := by change 0 < a*b*c*d; positivity
    have q : 0 < strictDist x 3 2 0 0 := by
      change 0 < (a-3*t)^2 + (b-2*t)^2 + (c-0*t)^2 + (d-0*t)^2
      simp only [zero_mul,sub_zero]
      positivity
    have r : strictDist x 2 2 2 1 ≤ 0 := by
      by_contra! h
      exact (mul_pos p (mul_pos h q)).not_ge ok
    change (a-2*t)^2 + (b-2*t)^2 + (c-2*t)^2 + (d-1*t)^2 ≤ 0 at r
    rw [one_mul] at r
    have h : 2 / Real.sqrt 13 = 2*t := by unfold t; ring
    rw [h]
    change _ ∧ _ ∧ _ ∧ d = t
    have z : (a-2*t)^2 = 0 ∧ (b-2*t)^2 = 0 ∧ (c-2*t)^2 = 0 ∧ (d-t)^2 = 0 := by
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [r,sq_nonneg (a-2*t),sq_nonneg (b-2*t),
        sq_nonneg (c-2*t),sq_nonneg (d-t)]
    simpa only [sq_eq_zero_iff,sub_eq_zero] using z
  · have le : a ≤ t := empty_le x empty
    have sm (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ a) : v^2 ≤ t^2 :=
      pow_le_pow_left₀ hv (hv'.trans le) 2
    linarith [sm a ha.le le_rfl,sm b hb.le hab,sm c hc.le (hbc.trans hab),
      sm d hd.le (hcd.trans (hbc.trans hab))]

#print axioms ordered_max_positive
end Cube4Maximum
