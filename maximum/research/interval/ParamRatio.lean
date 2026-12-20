import IntervalA
import Formula

namespace Cube4Maximum

theorem ratio_param (a d t : ℝ) (hd : 0 < d) (hle : d ≤ a)
    (hn : a^2+a^2+a^2+d^2 = 1) (ht : 0 < t)
    (hl : a+a-a-d ≤ t) (hu : t ≤ -a+a+a+d) :
    graphAt a a a d t = IntervalA.branchVolume t (d/a) ∧
    a = 1 / Real.sqrt (3+(d/a)^2) := by
  have ha := hd.trans_le hle
  have hs : Real.sqrt (3+(d/a)^2) = 1/a := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    linarith only [hn]
  constructor
  · have e := graph_chamber a a a d t le_rfl le_rfl hle hd ht hl hu
    have eg : graphAt a a a d t = chamber a a a d t / (48*a*a*a*d) := by
      rw [e,mul_div_cancel_left₀ _ (by positivity)]
    rw [eg]
    unfold chamber IntervalA.branchVolume IntervalA.branchS
    rw [hs]
    field_simp
    ring
  · rw [hs]
    field_simp

theorem attain_param (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (h1 : u < 1)
    (hl : 1-u < IntervalA.branchS t u) (hr : IntervalA.branchS t u < 1+u) :
    ∃ a d : ℝ, 0 < d ∧ d < a ∧ a^2+a^2+a^2+d^2 = 1 ∧
      graphAt a a a d t = IntervalA.branchVolume t u := by
  let r := Real.sqrt (3+u^2)
  have hrp : 0 < r := by unfold r; positivity
  have hs : r^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have hd : 0 < u/r := by positivity
  have hda := (div_lt_div_iff_of_pos_right hrp).mpr h1
  have hn : (1/r)^2+(1/r)^2+(1/r)^2+(u/r)^2 = 1 := by
    field_simp
    nlinarith
  change 1-u < t*r at hl
  change t*r < 1+u at hr
  refine ⟨1/r,u/r,hd,hda,hn,?_⟩
  have h := (ratio_param _ _ t hd hda.le hn ht (by field_simp; linarith)
    (by field_simp; linarith)).1
  rwa [show u/r/(1/r) = u by field_simp] at h

#print axioms ratio_param
#print axioms attain_param
end Cube4Maximum
