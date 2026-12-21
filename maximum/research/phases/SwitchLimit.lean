import SwitchBound
namespace Cube4Maximum.Switch
open Floor Filter Topology MeasureTheory intervalIntegral
set_option maxHeartbeats 3000000

theorem closed (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hd : 0 ≤ d)
    (n : a^2+b^2+c^2+d^2=1) (hc : 0 < c) (h : t < a+b+c+d) (lo : a-b-c-d < t)
    (pos : ∀ A B C D : ℝ, B ≤ A → C ≤ B → D ≤ C → 0 < D →
      A^2+B^2+C^2+D^2=1 → t < A+B+C+D → A-B-C-D < t →
      score A C D t ≤ slab A B C D t) :
    score a c d t ≤ slab a b c d t := by
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  let r (e : ℝ) := Real.sqrt (a^2+b^2+(max c e)^2+(max d e)^2)
  have rp (e : ℝ) : 0 < r e := by unfold r; positivity
  have rz : r 0 = 1 := by simp [r,max_eq_left hd,max_eq_left (hd.trans cd),n]
  have cr : Continuous r := by unfold r; fun_prop
  let F (e : ℝ) := slab (a/r e) (b/r e) (max c e/r e) (max d e/r e) t
  have ap (e : ℝ) := div_pos ha (rp e)
  have bp (e : ℝ) := div_pos hb (rp e)
  have rn (e : ℝ) := (rp e).ne'
  have cf : Continuous F := by
    unfold F slab
    apply continuous_parametric_intervalIntegral_of_continuous _ (by fun_prop)
    unfold Function.uncurry graphAt
    apply Continuous.div
    · apply continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      apply continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      simp_rw [width_eq _ _ _ (ap _) (bp _)]
      fun_prop (disch := intros; first | exact rn _ | exact (bp _).ne')
    · change Continuous (fun x : ℝ × ℝ => (8:ℝ)*(a/r x.1))
      fun_prop (disch := intros; exact rn _)
    · intro x
      change (8:ℝ)*(a/r x.1) ≠ 0
      exact mul_ne_zero (by norm_num) (ap _).ne'
  let U (e : ℝ) := a/r e+b/r e+max c e/r e+max d e/r e
  have cu : Continuous U := by unfold U; fun_prop (disch := intros; exact rn _)
  have su : t < U 0 := by simpa [U,rz,max_eq_left hd,max_eq_left (hd.trans cd)]
  let V (e : ℝ) := a/r e-b/r e-max c e/r e-max d e/r e
  have cv : Continuous V := by unfold V; fun_prop (disch := intros; exact rn _)
  have sv : V 0 < t := by simpa [V,rz,max_eq_left hd,max_eq_left (hd.trans cd)]
  let J (e : ℝ) := F e - score (a/r e) (max c e/r e) (max d e/r e) t
  have z : 0 ≤ J 0 := by
    have cj : Continuous J := by
      unfold J score
      by_cases h' : 101/100 ≤ t <;> simp only [h', ↓reduceIte] <;>
        fun_prop (disch := intros; exact rn _)
    apply ge_of_tendsto (cj.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds (cu.continuousAt (lt_mem_nhds su)),
      mem_nhdsWithin_of_mem_nhds (cv.continuousAt (gt_mem_nhds sv))] with e he eb eu ev
    apply sub_nonneg.mpr
    apply pos _ _ _ _ (div_le_div_of_nonneg_right ab (rp e).le)
      (div_le_div_of_nonneg_right (max_le bc (le_of_lt eb)) (rp e).le)
      (div_le_div_of_nonneg_right (max_le_max cd le_rfl) (rp e).le)
      (div_pos (lt_of_lt_of_le he (le_max_right _ _)) (rp e)) _ eu ev
    rw [div_pow,div_pow,div_pow,div_pow,← add_div,← add_div,← add_div,
      div_eq_iff (pow_ne_zero _ (rn e)),one_mul]
    exact (Real.sq_sqrt (by positivity)).symm
  simpa [J,F,rz,max_eq_left hd,max_eq_left (hd.trans cd),sub_nonneg] using z

end Cube4Maximum.Switch
