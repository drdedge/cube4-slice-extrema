import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Maximum

namespace Cube4Maximum
noncomputable section

def branchS (u : ℝ) := 27/100 * Real.sqrt (3+u^2)
def branchVolume (u : ℝ) := Real.sqrt (3+u^2) *
  ((3+u-branchS u)^3-(3-u-branchS u)^3-3*(1+u-branchS u)^3)/(48*u)

theorem branch_deriv (u : ℝ) (hu : 0 < u) :
    HasDerivAt branchVolume ((1-u)*Q u (branchS u)/(16*u^2*Real.sqrt (3+u^2))) u := by
  let t := Real.sqrt (3+u^2)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  have hi := hasDerivAt_id' u
  have hr : HasDerivAt (fun x : ℝ => Real.sqrt (3+x^2)) (u/t) u := by
    convert ((hi.pow 2).const_add 3).sqrt (by dsimp; positivity) using 1
    simp only [Pi.pow_apply]
    unfold t
    ring
  have hs : HasDerivAt branchS (u*branchS u/(3+u^2)) u := by
    convert hr.const_mul (27/100) using 1
    · rfl
    change u * (27/100*t) / (3+u^2) = 27/100*(u/t)
    rw [← ht2]
    field_simp
  have hN := ((((hi.const_add 3).sub hs).pow 3).sub
    (((hi.const_sub 3).sub hs).pow 3)).sub ((((hi.const_add 1).sub hs).pow 3).const_mul 3)
  convert (hr.mul hN).div (hi.const_mul 48) (by dsimp; positivity) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  have h := derivative_numerator u (branchS u)
  dsimp only at h
  change _ = _
  generalize htdef : Real.sqrt (3+u^2) = v
  have htv : v = t := htdef.symm
  rw [htv]
  field_simp
  rw [ht2]
  norm_num
  linarith only [congrArg (fun z : ℝ => (3+u^2)*z) h]

#print axioms branch_deriv
end
end Cube4Maximum
