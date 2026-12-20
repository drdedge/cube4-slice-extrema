import Chart
import Graph
import ContinuousGraph
import Limit
import Sorted
namespace Cube4Maximum
noncomputable section

-- Euclidean three-volume in the affine chart. The cube forces each
-- doubled free coordinate to lie in [-1,1].
open scoped Classical in
def chartVolume (a b c d : ℝ) :=
  chartJac a b c d * (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, ∫ x in (-1:ℝ)..1,
    if inCube (chart a b c d x y z) then (1:ℝ) else 0)

theorem chart_graph (a b c d : ℝ) (ha : 0 < a) (hn : a^2+b^2+c^2+d^2=1) :
    chartVolume a b c d = graphValue a b c d := by
  unfold chartVolume graphValue
  rw [chartJac_eq a b c d ha hn,one_div,inv_mul_eq_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro y hy
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx hy hz
  simp only [chart_cube a b c d x y z ha,abs_le.mpr hx,abs_le.mpr hy,abs_le.mpr hz,true_and]

theorem chart_signed (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hn : a^2+b^2+c^2+d^2=1) :
    chartVolume a b c d = signedValue a b c d :=
  (chart_graph a b c d ha hn).trans (graph_eq a b c d ha hb hc hd)

theorem chart_zero (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2+(0:ℝ)^2=1) : chartVolume a b c 0 ≤ 120778/100000 := by
  have ha : 0 < a := by nlinarith
  rw [chart_graph a b c 0 ha hn]
  by_cases hb : 0 < b
  · exact zero_limit (fun p => graphValue p.1 p.2.1 p.2.2.1 p.2.2.2)
      graph_eq a b c hab hbc hc hn (continuous_graph a b c 0 ha hb)
  have eb : b = 0 := by linarith
  have ec : c = 0 := by linarith
  have ea : a = 1 := by rw [eb,ec] at hn; nlinarith
  rw [ea,eb,ec]
  norm_num [graphValue,intervalIntegral.integral_const]

theorem ordered_volume :
    ∃ u : ℝ, 53567753/100000000 < u ∧ u < 53567754/100000000 ∧ poly u = 0 ∧
      (∃ a d : ℝ, 0 < d ∧ d < a ∧ a^2+a^2+a^2+d^2 = 1 ∧
        chartVolume a a a d = branchVolume u) ∧
      ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 ≤ d →
        a^2+b^2+c^2+d^2 = 1 → chartVolume a b c d ≤ branchVolume u ∧
        (chartVolume a b c d = branchVolume u →
          a = b ∧ b = c ∧ a = 1 / Real.sqrt (3+u^2) ∧ d = u*a) := by
  obtain ⟨u,h1,h2,hp,⟨x,y,hy,hyx,n,e⟩,hm⟩ := sorted_maximum
  have hx := hy.trans hyx
  refine ⟨u,h1,h2,hp,⟨x,y,hy,hyx,n,(chart_signed x x x y hx hx hx hy n).trans e⟩,?_⟩
  intro a b c d hab hbc hcd hd hn
  rcases hd.eq_or_lt with he | hd
  · subst d
    obtain ⟨v,v1,v2,_,hi,_⟩ := branch_peak
    obtain ⟨A,D,hD,hA,N,L,R,E⟩ := peak_normal v v1 v2
    have pos := hD.trans hA
    have hv := (hm A A A D le_rfl le_rfl hA.le hD N).1
    rw [signed_closed A A A D le_rfl le_rfl hA.le hD.le L.le R.le,E,
      mul_div_cancel_left₀ _ (by positivity)] at hv
    have low := (chart_zero a b c hab hbc hcd hn).trans_lt (hi.trans_le hv)
    exact ⟨low.le,fun eq => False.elim (low.ne eq)⟩
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  rw [chart_signed a b c d (hb.trans_le hab) hb hc hd hn]
  exact hm a b c d hab hbc hcd hd hn

#print axioms ordered_volume
end
end Cube4Maximum
