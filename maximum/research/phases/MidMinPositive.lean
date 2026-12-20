import MidMinPartition
import Formula

namespace Cube4Maximum
open Subdivision

theorem mid_min_positive (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 < d) (ht : 0 < t) (hh : 625*t^2 ≤ 256*(a^2+b^2+c^2+d^2))
    (hg : 17*(a^2+b^2+c^2+d^2) ≤ 100*t^2) (h0 : a < b+c+d+t) :
    ∃ r : ℝ,
    let u := 100*(a+b)+r*(c+d)
    let S := a^2+b^2+c^2+d^2
    48*(20000*S+u^2-200*u*t)+100*c^2 ≤ 200*u*S*(48*graphAt a b c d t) := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ne : row a b c d t ≠ zero := fun h => ht.ne' (congrFun h 4)
  simp only [sq] at hh hg
  rcases midMinPartition (row a b c d t) hab hbc hcd hd.le ht.le ne
      (sub_nonneg.mpr hh) (sub_nonneg.mpr hg) with h|h
  · obtain ⟨r,h⟩ := h
    refine ⟨r,?_⟩
    rw [graph_total _ _ _ _ _ ha hb hc hd] at h
    let u := 100*(a+b)+r*(c+d)
    let S := a*a+b*b+c*c+d*d
    change 0 ≤ 200*u*S*(t*(48*a*b*c*d*graphAt a b c d t)) -
      t*(48*(20000*S+u*u-200*u*t)+100*(c*c))*(a*b*c*d) at h
    dsimp only
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d*t)
    convert h using 1
    unfold u S
    ring
  · unfold midMinAxis at h
    simp only [List.map_cons,List.map_nil,InCone] at h
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs',_,⟨u,hu,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := h
    have hA := congrFun ex 0
    have hB := congrFun ex 1
    have hC := congrFun ex 2
    have hD := congrFun ex 3
    have hT := congrFun ex 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
    linarith

#print axioms mid_min_positive
end Cube4Maximum
