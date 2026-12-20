import RestCheck
import SlabInt

namespace Cube4Maximum.RestMin
open Subdivision Filter Topology intervalIntegral
set_option maxHeartbeats 2200000
noncomputable section

def pair (t : ℝ) := Real.sqrt 2-t
def triple (t : ℝ) := 3*Real.sqrt 3*(3+t^2)/8-9*t/4
def diag (t : ℝ) := 4/3-2*t^2+t^3

/-- Strictness survives taking the limit to a coordinate face. -/
def lower (a b c d t : ℝ) :=
  min (pair t+((a-b)^2+c^2)/40000)
    (min (triple t+((a-c)^2+d^2)/40000) (diag t+(a-d)^2/40000))

private theorem margin (e L f y : ℝ) (he : 0 ≤ e) (hl : 1 ≤ L) (hu : L ≤ 4)
    (h : e ≤ 10000*L*(f-y)) : y+e/40000 ≤ f := by
  have p := nonneg_of_mul_nonneg_right (he.trans h) (show 0 < 10000*L by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr hu) p]

private theorem pair_bound (L t : ℝ) (hl : 1 ≤ L) (hu : L ≤ 2) :
    L*pair t ≤ (L^2+2)/2-L*t-4/100*(2-L^2)^2 := by
  let u := Real.sqrt 2
  have sq : u^2 = 2 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ 1/2-4/100*(L+u)^2 := by
    have hp : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith [show L+u ≤ 7/2 by nlinarith]
  have z : 2-L^2=(u-L)*(u+L) := by nlinarith
  rw [z]
  unfold pair
  change L*(u-t) ≤ _
  linarith only [mul_nonneg (sq_nonneg (u-L)) pos,sq]

private theorem triple_bound (L t : ℝ) (hl : 1 ≤ L) (hu : L ≤ 2) :
    L*triple t ≤ 3/16*(3+t^2)*(L^2+3)-9/4*L*t-4/100*(3-L^2)^2 := by
  let u := Real.sqrt 3
  have sq : u^2 = 3 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ 3/16*(3+t^2)-4/100*(L+u)^2 := by
    have hp : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith [show L+u ≤ 15/4 by nlinarith,sq_nonneg t]
  have z : 3-L^2=(u-L)*(u+L) := by nlinarith
  rw [z]
  change L*(3*u*(3+t^2)/8-9*t/4) ≤ _
  linarith only [mul_nonneg (sq_nonneg (u-L)) pos,sq,congrArg (· * t^2) sq]

private theorem diag_bound (L t : ℝ) (hl : 1 ≤ L) (ht : 0 ≤ t) (hu : t ≤ 1) :
    L*diag t ≤ (4-6*t^2)*(L^2+4)/12+L*t^3+2/108*(4-L^2)^2 := by
  have pos : 0 ≤ (4-6*t^2)/12+2/108*(2+L)^2 := by nlinarith
  unfold diag
  linarith only [mul_nonneg (sq_nonneg (2-L)) pos]

theorem from_goal (a b c d t f : ℝ) (hn : a^2+b^2+c^2+d^2=1)
    (ha : 0 < a*b*c*d) (ht : 0 < t) (hu : t ≤ 1)
    (goal : restGoal (row a b c d t) (t*(48*a*b*c*d*f))) :
    lower a b c d t ≤ f := by
  obtain ⟨r,l,hr,hl,lo,hi,n,en,h⟩ := goal
  have S : barS (row a b c d t) = 1 := by simpa [barS,row,pow_two] using hn
  rw [S] at lo hi h
  change t*(48*a*b*c*d*f)=t*n at en
  rw [← mul_left_cancel₀ ht.ne' en] at h
  have short : 0 ≤ 10000*((restScale r:ℝ)*1000000*(l*f)-restB 1 t l r) -
      restScale r*100000000*restError (row a b c d t) r := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 48*(a*b*c*d) by positivity)
    change 0 ≤ 10000*((restScale r:ℝ)*1000000*(l*(1^2*(48*a*b*c*d*f))) -
      48*((a*b*c*d)*restB 1 t l r)) -
      48*restScale r*100000000*((a*b*c*d)*(1*restError (row a b c d t) r)) at h
    convert h using 1
    ring
  have lb : 1 ≤ l/100 := by nlinarith
  unfold lower
  rcases hr with rfl | rfl | rfl <;> norm_num [restB,restScale,restError,row] at short hi
  · have ub : l/100 ≤ 2 := by nlinarith
    apply min_le_of_left_le
    apply margin _ _ _ _ (by positivity) lb (by linarith)
    linarith only [short,pair_bound _ t lb ub]
  · have ub : l/100 ≤ 2 := by nlinarith
    apply min_le_of_right_le
    apply min_le_of_left_le
    apply margin _ _ _ _ (by positivity) lb (by linarith)
    linarith only [short,triple_bound _ t lb ub]
  · have ub : l/100 ≤ 4 := by nlinarith
    apply min_le_of_right_le
    apply min_le_of_right_le
    apply margin _ _ _ _ (by positivity) lb ub
    linarith only [short,diag_bound _ t lb ht.le hu]

end
end Cube4Maximum.RestMin
