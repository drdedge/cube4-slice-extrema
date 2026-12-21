import RangePartition
import Formula
import CrestCompare

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 1600000

private theorem range_compare (l j t v M : ℝ) (hl : j ≤ l) (hj : 0 < j)
    (hu : 0 ≤ 80*j-l) (ht : 0 ≤ t) (ht' : t ≤ 14/10) (hm : 0 ≤ M)
    (hp : 10000*j^3*l*(48*v) ≤
      9*(10000*(j^2*((3+t^2)*(l^2+3*j^2))-12*j^3*l*t) -
        7000*(3*j^2-l^2)^2-j^4*M)) :
    v ≤ 3*Real.sqrt 3/8*(Real.sqrt 3-t)^2-M/10^7 := by
  let r := Real.sqrt 3
  have sq : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : 17/10 ≤ r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have lp := hj.trans_le hl
  have aux : 27/10*j ≤ l+r*j := by nlinarith
  have q : 0 ≤ 7000*(l+r*j)^2-10000*j^2*(r^2+t^2) := by
    have u : r^2+t^2 ≤ 3+(14/10)^2 := by nlinarith
    nlinarith only [pow_le_pow_left₀ (by positivity) aux 2, sq_nonneg j,
      mul_le_mul_of_nonneg_left u (sq_nonneg j)]
  have err := mul_nonneg (sq_nonneg (l-r*j)) q
  have margin := mul_nonneg (show 0 ≤ 9*j - 48/1000*l by linarith)
    (show 0 ≤ j^3*M by positivity)
  rw [show (12:ℝ) = 4*r^2 by rw [sq]; norm_num, ← sq] at hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < j^3*l)
  linarith only [hp,err,margin]

theorem range_bound (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (hn : a^2+b^2+c^2+d^2=1) (hl : 129/100 ≤ t) (hu : t ≤ 14/10)
    (hs : t < a+b+c+d) :
    graphAt a b c d t ≤ (2-t)^3/3-(a-d)^2/10^7 ∨
    graphAt a b c d t ≤ 3*Real.sqrt 3/8*(Real.sqrt 3-t)^2-((a-c)^2+d^2)/10^7 := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ht : 0 < t := by linarith
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  have norm : barS (row a b c d t) = 1 := by simp only [sq] at hn; exact hn
  have hH : 0 ≤ rangeH (row a b c d t) := by
    unfold rangeH
    rw [norm]
    change 0 ≤ 10000*(t*t)-16641*1
    nlinarith
  have hG : 0 ≤ rangeG (row a b c d t) := by
    unfold rangeG
    rw [norm]
    change 0 ≤ 19600*1-10000*(t*t)
    nlinarith
  rcases rangePartition (row a b c d t) hab hbc hcd hd.le ht.le ne hH hG with
    goals|h
  · have sum : a+b+c+d ≤ 2 := by
      nlinarith only [hn, sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
        sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
    rcases goals with ⟨l,j,hj,h₀,hw,hq,hp⟩|⟨l,j,hj,h₀,hw,hq,hp⟩
    all_goals
      change 0 ≤ 20*j*(a+b+c+d)-l at hw
      have top : 0 ≤ 80*j-l := by linarith only [hw,mul_le_mul_of_nonneg_left sum hj.le,hj]
      rw [graph_total _ _ _ _ _ ha hb hc hd] at hp
      have p0 : row a b c d t 0 = a := rfl
      have p1 : row a b c d t 1 = b := rfl
      have p2 : row a b c d t 2 = c := rfl
      have p3 : row a b c d t 3 = d := rfl
      have p4 : row a b c d t 4 = t := rfl
    · change 0 ≤ 2*l^2+4*j*l*(a+b+c+d)-6*j^2*t^2 at hq
      have pos : 0 < l := by
        rcases h₀.eq_or_lt with h|h
        · rw [← h] at hq
          linarith only [hq,show 0 < j^2*t^2 by positivity]
        · exact h
      refine .inl (crest_compare l j t _ _ _ pos hj sum top hq ?_)
      unfold crestP at hp
      rw [norm] at hp
      apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d*t)
      simp only [p0,p1,p2,p3,p4] at hp
      linarith only [hp]
    · rw [norm] at hq
      have bot : j ≤ l := by nlinarith only [h₀,hj,hq]
      refine .inr (range_compare l j t _ _ bot hj top ht.le hu (by positivity) ?_)
      unfold rangeTriple at hp
      rw [norm] at hp
      apply le_of_mul_le_mul_left _ (by positivity : 0 < a*b*c*d*t)
      simp only [p0,p1,p2,p3,p4] at hp
      linarith only [hp]
  · simp only [rangeEmpty,List.map_cons,List.map_nil,InCone] at h
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs',_,⟨u,hu',_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := h
    have hA := congrFun ex 0
    have hB := congrFun ex 1
    have hC := congrFun ex 2
    have hD := congrFun ex 3
    have hT := congrFun ex 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
    linarith only [hs,hA,hB,hC,hD,hT,hp,hq,hr,hs',hu']

#print axioms range_bound
end Cube4Maximum
