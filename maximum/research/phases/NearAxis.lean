import Residual
import TailIntegral

namespace Cube4Maximum
open PairSection
set_option maxHeartbeats 1800000

private theorem nonpair (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (n : a^2+b^2+c^2+d^2=1)
    (ht : 1 < t) (hu : t ≤ 107/100) :
    graphAt a b c d t < tail (peak t) t := by
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have half : 1/2 ≤ a := by
    have ca := bc.trans ab
    nlinarith [sq_le_sq₀ hb.le ha.le |>.mpr ab,sq_le_sq₀ hc.le ha.le |>.mpr ca,
      sq_le_sq₀ hd ha.le |>.mpr (cd.trans ca)]
  let r := Real.sqrt (b^2+c^2+d^2)
  have hr : 0 < r := by unfold r; positivity
  have rn : r^2 = b^2+c^2+d^2 := Real.sq_sqrt (by positivity)
  have hn : a^2+r^2 = 1 := by linarith
  have at' : 0 < t-a := by nlinarith [sq_nonneg r]
  let q := min ((t-a)/r) (4/5)
  have qp : 0 < q := lt_min (div_pos at' hr) (by norm_num)
  have hs : r*q ≤ t-a := by
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp (min_le_left _ _)
  have lower := residual_strict b c d r q bc cd hd hc hr rn qp (min_le_right _ _)
  have upper := tail_integral a b c d t r q ha hb hc hd hr qp hs
  exact residual_bound a r t _ half hr hn ht hu (by
    change 2*a*graphAt a b c d t + q < 1
    linarith only [upper,lower])

/-- From the face to the equal-pair regime, the two leading magnitudes
are determined by their sum and the unit norm. -/
theorem near_axis_max (t : ℝ) (ht : 1 < t) (hu : t ≤ 107/100) :
    (∃ y : Vector4, unitNormal y ∧ volumeAt y t = tail (peak t) t) ∧
    ∀ x : Vector4, unitNormal x →
      volumeAt x t ≤ tail (peak t) t ∧
      (volumeAt x t = tail (peak t) t ↔
        mag x 2 = 0 ∧ mag x 3 = 0 ∧ mag x 0+mag x 1 = peak t) := by
  have big : t < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨a,b,_,_,n,e⟩ := (high_attained ht big).2
  refine ⟨⟨_,by simpa [unitNormal,Fin.sum_univ_four] using n,e⟩,?_⟩
  intro x hx
  obtain ⟨ab,bc,cd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  rw [volumeAt_graph _ _ hx]
  rcases (hd.trans cd).eq_or_lt with h|h
  · have d : mag x 3 = 0 := by linarith
    have hb := (hd.trans cd).trans bc
    rw [← h,d] at hn ⊢
    norm_num at hn
    have norm : unitNormal ![mag x 0,mag x 1,0,0] := by
      simpa [unitNormal,Fin.sum_univ_four] using hn
    have p := high ab hb hn ht big
    dsimp only at p
    rw [volumeAt_graph _ _ norm,mag_of_sorted ![mag x 0,mag x 1,0,0] ab hb le_rfl le_rfl] at p
    simpa using And.intro p.2.1 p.2.2.2
  · have p := nonpair _ _ _ _ _ ab bc cd hd h hn ht hu
    exact ⟨p.le,iff_of_false p.ne (fun e => h.ne' e.1)⟩

#print axioms near_axis_max
end Cube4Maximum
