import FirstSlab
import PairSection

namespace Cube4Maximum
open MeasureTheory intervalIntegral
set_option maxHeartbeats 1500000

/-- The residual three-coordinate slab beats the axial minimum strictly
when the second residual coordinate is nonzero. -/
theorem residual_strict (b c d r q : ℝ) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (hr : 0 < r) (n : r^2 = b^2+c^2+d^2)
    (hp : 0 < q) (hq : q ≤ 4/5) :
    q < ∫ s in (0:ℝ)..q, graphAt (b/r) (c/r) (d/r) 0 s := by
  let x : Vector4 := ![b/r,c/r,d/r,0]
  have hx : unitNormal x := by
    rw [unitNormal,Fin.sum_univ_four]
    change (b/r)^2+(c/r)^2+(d/r)^2+(0:ℝ)^2 = 1
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,← n,div_self (by positivity)]
    norm_num
  have ab := div_le_div_of_nonneg_right bc hr.le
  have de := div_le_div_of_nonneg_right cd hr.le
  have dz := div_nonneg hd hr.le
  have lt : q < 2*(Real.sqrt 2-1) := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨h,e⟩ := first_slab_min x hx hp lt.le
  have ne : ¬orbit x ![1,0,0,0] := by
    rw [orbit_sorted_iff _ _ _ _ _ zero_le_one le_rfl le_rfl le_rfl]
    intro z
    have p := z.2.1
    rw [mag_of_sorted x ab de dz le_rfl] at p
    exact (div_pos hc hr).ne' p
  have strict := lt_of_le_of_ne h (fun a => ne ((e.mp a.symm).resolve_right (fun f => lt.ne f.1)))
  rw [volume_slab4 x q hx hp.le] at strict
  have eq : slabAt x q = ∫ s in (0:ℝ)..q, graphAt (b/r) (c/r) (d/r) 0 s := by
    apply integral_congr
    intro s _
    rw [volumeAt_graph _ _ hx,mag_of_sorted x ab de dz le_rfl]
    rfl
  rw [← eq]
  exact lt_of_not_ge (fun p => strict.not_ge (ENNReal.ofReal_le_ofReal p))

open PairSection

/-- Optimise the two-coordinate comparison after grouping the other three
coordinates by their Euclidean norm. -/
theorem residual_bound (a r t v : ℝ) (ha : 1/2 ≤ a) (hr : 0 < r)
    (hn : a^2+r^2=1) (ht : 1 < t) (hu : t ≤ 107/100)
    (h : 2*a*v + min ((t-a)/r) (4/5) < 1) :
    v < tail (peak t) t := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have low : 14/10 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have big := show t < Real.sqrt 2 by linarith
  have ap : 0 < a := by linarith
  rcases le_total ((t-a)/r) (4/5) with e|e
  · rw [min_eq_left e] at h
    have hs : t < a+r := by linarith [(div_le_iff₀ hr).mp e]
    have hs' : a+r ≤ Real.sqrt 2 := by nlinarith [sq_nonneg (a-r)]
    apply lt_of_lt_of_le _ (tail_le_peak ht big hs hs')
    rw [tail,show (a+r)^2-1 = 2*a*r by linarith]
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [(div_lt_iff₀ hr).mp (show (t-a)/r < 1-2*a*v by linarith)]
  · rw [min_eq_right e] at h
    apply lt_of_lt_of_le _ (tail_le_peak ht big big le_rfl)
    rw [tail,sq]
    have small : v < 1/5 := by
      by_contra! p
      nlinarith
    linarith

#print axioms residual_strict
#print axioms residual_bound
end Cube4Maximum
