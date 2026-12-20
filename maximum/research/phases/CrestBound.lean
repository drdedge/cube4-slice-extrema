import Formula
import CrestPartition
import CrestCompare

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 1500000

theorem crest_bound (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (hn : a^2+b^2+c^2+d^2=1) (hl : 14/10 ≤ t) (hu : t ≤ 17/10)
    (hs : t < a+b+c+d) :
    graphAt a b c d t ≤ (2-t)^3/3-(a-d)^2/10^7 := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ht : 0 < t := by linarith
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  have norm : barS (row a b c d t) = 1 := by simp only [sq] at hn; exact hn
  have hH : 0 ≤ crestH (row a b c d t) := by
    unfold crestH
    rw [norm]
    change 0 ≤ 100*(t*t)-196*1
    nlinarith
  have hG : 0 ≤ crestG (row a b c d t) := by
    unfold crestG
    rw [norm]
    change 0 ≤ 289*1-100*(t*t)
    nlinarith
  rcases crestPartition (row a b c d t) hab hbc hcd hd.le ht.le ne hH hG with
    ⟨l,j,hj,h₀,hw,hq,hp⟩|h
  · have sum : a+b+c+d ≤ 2 := by
      nlinarith only [hn, sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
        sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
    change 0 ≤ 2*l^2+4*j*l*(a+b+c+d)-6*j^2*t^2 at hq
    change 0 ≤ 20*j*(a+b+c+d)-l at hw
    have pos : 0 < l := by
      rcases h₀.eq_or_lt with h|h
      · rw [← h] at hq
        linarith only [hq,show 0 < j^2*t^2 by positivity]
      · exact h
    refine crest_compare l j t _ _ _ pos hj sum ?_ hq ?_
    · linarith only [hw,mul_le_mul_of_nonneg_left sum hj.le,hj]
    rw [graph_total _ _ _ _ _ ha hb hc hd] at hp
    unfold crestP at hp
    rw [norm] at hp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d*t)
    have p0 : row a b c d t 0 = a := rfl
    have p1 : row a b c d t 1 = b := rfl
    have p2 : row a b c d t 2 = c := rfl
    have p3 : row a b c d t 3 = d := rfl
    have p4 : row a b c d t 4 = t := rfl
    simp only [p0,p1,p2,p3,p4] at hp
    linarith only [hp]
  · simp only [crestEmpty,List.map_cons,List.map_nil,InCone] at h
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs',_,⟨u,hu',_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := h
    have hA := congrFun ex 0
    have hB := congrFun ex 1
    have hC := congrFun ex 2
    have hD := congrFun ex 3
    have hT := congrFun ex 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
    linarith only [hs,hA,hB,hC,hD,hT,hp,hq,hr,hs',hu']

#print axioms crest_bound
end Cube4Maximum
