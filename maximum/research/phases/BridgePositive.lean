import BridgePartition
import BridgeBound
import Formula

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 2000000

private theorem bridge_range (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 < d) (hn : a^2+b^2+c^2+d^2=1) (m : ℕ) :
    let l := bridgeL (row a b c d t) m
    let j := bridgeJ m
    0 < j ∧ j ≤ l ∧ l ≤ 2*j := by
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have cd := mul_le_mul (hcd.trans hbc) (hcd.trans (hbc.trans hab)) hd.le hb.le
  have cb := mul_le_mul hbc (hbc.trans hab) hc.le hb.le
  have s : 1 ≤ a+b := by nlinarith
  rcases m with _|(_|m) <;> norm_num [bridgeL,bridgeJ,bridgeWeight,row]
  · exact ⟨by linarith,by nlinarith [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-c-d)]⟩
  · have h : (11*(a+b+c)+6*d)^2 ≤ 399 := by
      nlinarith only [hn,sq_nonneg (11*a-11*b),sq_nonneg (11*a-11*c),
        sq_nonneg (11*b-11*c),sq_nonneg (6*a-11*d),sq_nonneg (6*b-11*d),sq_nonneg (6*c-11*d)]
    exact ⟨by linarith,by nlinarith only [h,sq_nonneg (11*(a+b+c)+6*d-20)]⟩
  · exact ⟨by linarith,by nlinarith [sq_nonneg (a-b),sq_nonneg c,sq_nonneg d]⟩

theorem bridge_positive (t : ℝ) (hl : 4/23 ≤ t) (hu : t ≤ 129/500) :
    ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 < d → a^2+b^2+c^2+d^2=1 →
      (a-d)^2 ≤ 8000000*(4/3-2*t^2+t^3-graphAt a b c d t) := by
  intro a b c d hab hbc hcd hd hn
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ht : 0 < t := by linarith
  let x := row a b c d t
  have ne : x ≠ zero := fun h => ht.ne' (congrFun h 4)
  have hs : barS x = 1 := by
    change a*a+b*b+c*c+d*d = 1
    simpa only [sq] using hn
  obtain ⟨m,K,hk,hp⟩ := bridgePartition x hab hbc hcd hd.le ht.le ne
    (by unfold bridgeH; rw [hs]; change 0 ≤ 529*(t*t)-16*1; nlinarith)
    (by unfold bridgeG; rw [hs]; change 0 ≤ 16641*1-250000*(t*t); nlinarith)
  let l := bridgeL x m
  let j := bridgeJ m
  obtain ⟨pj,hj,h2⟩ := bridge_range a b c d t hab hbc hcd hd hn m
  have jp : 0 < j := pj
  have ll : 1 ≤ l/j := (one_le_div jp).mpr hj
  refine bridge_gap (l/j) K a b c d t ll ((div_le_iff₀ jp).mpr h2) hl ?_ ?_
  · rcases hk with h | ⟨h,e⟩
    · exact .inl (by rw [h]; norm_num)
    rw [hs] at e
    change 49*j^2*1 ≤ 25*l^2 at e
    refine .inr ⟨by rw [h]; norm_num, (le_div_iff₀ jp).mpr ?_⟩
    nlinarith [(one_le_div jp).mp ll]
  · unfold bridgeP at hp
    rw [hs] at hp
    unfold x at hp
    rw [graph_total _ _ _ _ _ ha hb hc hd] at hp
    change 0 ≤ a*b*c*d*t*(10000*(384*l^2*1*j^2-32*l^4-192*t^2*(l^2+4*1*j^2)*j^2+
      384*l*t^3*j^3+K*(4*1*j^2-l^2)^2)-1*(a-d)^2*j^4)-
      80000*l*1^2*(t*(48*a*b*c*d*graphAt a b c d t))*j^3 at hp
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < a*b*c*d*t*j^4)
    convert hp using 1
    field_simp

#print axioms bridge_positive
end Cube4Maximum
