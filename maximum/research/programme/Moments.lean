import Ramp

namespace Cube4Maximum.Moments
noncomputable section

/- These are reduced integrals for ∑ xᵢ^m, m even, divided by √13.
The following geometric reduction is on paper. At height 1/2 in ray
coordinates, solve 3x + 2y = 1/2 for x. Both free coordinates contribute
their ordinary unit-interval moments and the chart factor is 1/3. -/
def pair (m : ℕ) : ℝ :=
  (∫ y in (-1/2:ℝ)..1/2, ((1/2-2*y)/3)^m + y^m + 2*(1/2)^m/(m+1))/3

/- For 2(x+y+z)+w = 1/2 set h=(1/2-w)/2. Solving for z gives chart
factor 1/2. At x the available y length is 1−|h−x|, with total area
3/4−h². Splitting the xᵐ integral at h gives the term repeated three
times by symmetry. This reduction also lies outside Lean. -/
def triple (m : ℕ) : ℝ :=
  (∫ w in (-1/2:ℝ)..1/2,
    let h := (1/2-w)/2
    3*((1/2)^m/(m+1) - 2*(1/2)^(m+2)/(m+2) -
      2*h^(m+2)/((m+1)*(m+2))) + w^m*(3/4-h^2))/2

private theorem monomial (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, x^n) = b^(n+1)/(n+1:ℝ) - a^(n+1)/(n+1:ℝ) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x^(n+1)/(n+1:ℝ))
  · intro x _
    convert ((hasDerivAt_id' x).pow (n+1)).div_const (n+1:ℝ) using 1
    simp
    field_simp
  · exact (by fun_prop : Continuous (fun x : ℝ => x^n)).intervalIntegrable _ _

private theorem linear (a b : ℝ) : (∫ x in a..b, x) = b^2/2 - a^2/2 := by
  have h := monomial a b 1
  norm_num at h
  exact h

theorem gaps : pair 2 - triple 2 = 37/12960 ∧ pair 4 - triple 4 = 493/544320 := by
  unfold pair triple
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add,
     intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
     monomial, linear, smul_eq_mul]
  norm_num

#print axioms gaps
end
end Cube4Maximum.Moments
