import Offset

/-! Angular critical equations for a sorted unit normal (a,b,c,0).
For N/(8abc) these are a N_a − N = m a² and the cyclic equations.
All formulae are valid on the sign walls too, since (x₊)² is C¹. -/
namespace Cube4Maximum.TripleSection
set_option maxHeartbeats 900000

private theorem width_affine (a b t y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    width a b (-t+y) =
      (ramp 1 (a+b-t+y) - ramp 1 (a-b-t+y) -
       ramp 1 (-a+b-t+y) + ramp 1 (-a-b-t+y))/b := by
  rw [width_eq _ _ _ ha hb]
  simp only [ramp,pow_one]
  ring_nf

theorem formula (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    graphAt a b c 0 t =
      (ramp 2 (a+b+c-t) - ramp 2 (a+b-c-t) -
       ramp 2 (a-b+c-t) + ramp 2 (a-b-c-t) -
       ramp 2 (-a+b+c-t) + ramp 2 (-a+b-c-t) +
       ramp 2 (-a-b+c-t) - ramp 2 (-a-b-c-t))/(8*a*b*c) := by
  simp only [graphAt,zero_mul,add_zero,width_affine a b _ _ ha hb,
    intervalIntegral.integral_const,smul_eq_mul]
  simp (disch := apply Continuous.intervalIntegrable; unfold ramp; fun_prop) only
    [intervalIntegral.integral_div, intervalIntegral.integral_sub,
     intervalIntegral.integral_add, integrate_ramp 1 (by decide) c _ hc]
  norm_num
  ring_nf

/-- Common elimination for the one-cap and four-cap chambers.
One cap has p=2(a+b+c−t), q=(a+b+c−t)². Four caps have
p=4(a+b+c), q=4(ab+bc+ca)−2(a²+b²+c²+t²), shifting m by 8. -/
theorem two_levels (a b c p q : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) :
    (∃ m, p*a-q=m*a^2 ∧ p*b-q=m*b^2 ∧ p*c-q=m*c^2) ↔
    (a=b ∧ b=c) ∨ (a=b ∧ p*b*c=q*(b+c)) ∨ (b=c ∧ p*a*b=q*(a+b)) ∨
    (a=c ∧ p*b*c=q*(b+c)) := by
  constructor
  · rintro ⟨m,A,B,C⟩
    have pair (x y : ℝ) (X : p*x-q=m*x^2) (Y : p*y-q=m*y^2) (ne : x ≠ y) :
        p*x*y=q*(x+y) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination x^2*Y - y^2*X
    by_cases ab : a=b
    · by_cases bc : b=c
      · exact .inl ⟨ab,bc⟩
      exact .inr (.inl ⟨ab,pair b c B C bc⟩)
    by_cases bc : b=c
    · exact .inr (.inr (.inl ⟨bc,pair a b A B ab⟩))
    have e := pair b c B C bc
    have h : q*b*(a-c)=0 := by linear_combination c*(pair a b A B ab) - a*e
    have hq : q*b ≠ 0 := by
      apply mul_ne_zero _ hb.ne'
      intro z
      rw [z,zero_mul] at e
      exact (by positivity : 0 < p*b*c).ne' e
    exact .inr (.inr (.inr ⟨sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq),e⟩))
  · intro h
    refine ⟨(p*b-q)/b^2, ?_, by field_simp, ?_⟩
    · field_simp
      rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,e⟩|⟨rfl,e⟩
      · ring
      · ring
      · linear_combination (b-a)*e
      · linear_combination (b-a)*e
    · field_simp
      rcases h with ⟨_,rfl⟩|⟨_,e⟩|⟨rfl,_⟩|⟨_,e⟩
      · ring
      · linear_combination (b-c)*e
      · ring
      · linear_combination (b-c)*e

/-- With two caps N = 4c(a+b−t). The two leading coordinates both equal t. -/
theorem two_caps (a b c t : ℝ) (hc : 0 < c)
    (h : ∃ m, 4*c*(t-b)=m*a^2 ∧ 4*c*(t-a)=m*b^2 ∧ 0=m*c^2) :
    a=t ∧ b=t := by
  obtain ⟨m,A,B,C⟩ := h
  have hm := (mul_eq_zero.mp C.symm).resolve_right (by positivity)
  rw [hm,zero_mul] at A B
  have ea := (mul_eq_zero.mp A).resolve_left (by positivity)
  have eb := (mul_eq_zero.mp B).resolve_left (by positivity)
  exact ⟨by linarith,by linarith⟩

/-- For three active signs put x=b+c+t−a. Then N=8bc−x².
The distinct branch is parametrised by s=b+c. -/
theorem three_caps (a b c t x m : ℝ) (hx : x=b+c+t-a) (xp : 0 < x)
    (n : a^2+b^2+c^2=1)
    (A : 2*a*x-8*b*c+x^2=m*a^2)
    (B : x^2-2*b*x=m*b^2) (C : x^2-2*c*x=m*c^2) :
    (b=c ∧ (2*a*x-8*b^2+x^2)*b^2=(x^2-2*b*x)*a^2) ∨
    ((a-t)*(b+c)=1-a^2 ∧ 3*a^2+2*a*(b+c)=3*(b+c)^2+1) := by
  by_cases h : b=c
  · left
    subst c
    exact ⟨rfl,by linear_combination b^2*A - a^2*B⟩
  right
  have d : m*(b+c) = -2*x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination C-B
  have e : x*(b+c) = 2*b*c := by
    apply mul_left_cancel₀ xp.ne'
    linear_combination (b+c)*B + b^2*d
  constructor
  · linear_combination (b+c)*hx - e + n
  · apply mul_left_cancel₀ xp.ne'
    linear_combination (b+c)*A + a^2*d - x*e - 4*(b+c)*e + x*n

/-- Two caps give a product of deviations from the two leading
coordinates, so the critical value has opposite errors on either side. -/
theorem two_cap_gap (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    1/(2*t) - (a+b-t)/(2*a*b) = (a-t)*(b-t)/(2*a*b*t) := by
  field_simp
  ring

/-- In (a,s) coordinates, s=b+c, the three-cap volume is F(a,s)/4.
The envelope R(a) is attained at s = (1−a²)/(a−t). -/
noncomputable def F (t a s : ℝ) := (4-(s+t-a)^2/(s^2-(1-a^2)))/a
noncomputable def R (t a : ℝ) := (3*(1-a^2)+(a-t)^2)/(a*(1-a^2))

theorem volume_three (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : a^2+b^2+c^2=1) :
    (8*b*c-(b+c+t-a)^2)/(8*a*b*c) = F t a (b+c)/4 := by
  unfold F
  rw [show (b+c)^2-(1-a^2) = 2*b*c by linarith]
  field_simp
  ring

theorem graph_three (a b c t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (hc : 0 < c)
    (n : a^2+b^2+c^2=1)
    (l : a-b-c ≤ t) (l' : -a+b+c ≤ t) (u : t ≤ a-b+c) :
    graphAt a b c 0 t = F t a (b+c)/4 := by
  rw [formula _ _ _ _ (by linarith) (by linarith) hc, ← volume_three a b c t
    (by linarith) (by linarith) hc n]
  simp only [ramp, max_eq_left (show 0 ≤ a+b+c-t by linarith),
    max_eq_left (show 0 ≤ a+b-c-t by linarith), max_eq_left (show 0 ≤ a-b+c-t by linarith),
    max_eq_right (show a-b-c-t ≤ 0 by linarith), max_eq_right (show -a+b+c-t ≤ 0 by linarith),
    max_eq_right (show -a+b-c-t ≤ 0 by linarith), max_eq_right (show -a-b+c-t ≤ 0 by linarith),
    max_eq_right (show -a-b-c-t ≤ 0 by linarith)]
  ring

theorem transverse (t a s : ℝ) (ha : 0 < a) (d : 0 < 1-a^2)
    (hs : 0 < s^2-(1-a^2)) :
    R t a - F t a s =
      ((a-t)*s-(1-a^2))^2 / (a*(1-a^2)*(s^2-(1-a^2))) := by
  unfold R F
  field_simp
  ring

/-- At the asymmetric branch the transversal maximum is a strict
minimum along the envelope. -/
theorem longitudinal (t a s z : ℝ) (ha : 0 < a) (d : 0 < 1-a^2)
    (h : (a-t)*s=1-a^2) (e : 3*a^2+2*a*s=3*s^2+1)
    (hz : 0 < z) (dz : 0 < 1-z^2) (ne : z ≠ a) :
    R t a < R t z := by
  have g : (-6*a+2*(a-t))*a*(1-a^2)-(1-3*a^2)*(3*(1-a^2)+(a-t)^2)=0 := by
    linear_combination (a-t)^2*e + (3*((a-t)*s+(1-a^2))-2*a*(a-t))*h
  unfold R
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have pos : 0 < (z-a)^2*((3*z+4*a)*(1-a^2)+(z+2*a)*(a-t)^2) := by
    have := sub_ne_zero.mpr ne
    positivity
  convert pos using 1
  linear_combination (z-a)*g

#print axioms two_levels
#print axioms two_caps
#print axioms three_caps
#print axioms two_cap_gap
#print axioms graph_three
#print axioms transverse
#print axioms longitudinal
end Cube4Maximum.TripleSection
