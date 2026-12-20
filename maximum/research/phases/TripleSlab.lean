import TripleSection
import SlabNear

/-! Algebraic reduction of the three-coordinate slab equations.
For the cap numerator N = sum of active signed cubes, use its three
partial derivatives A, B, C. The positive denominator is 24abc.
The statements below classify the angular equations; they do not
assume that every solution is an extremum. -/
namespace Cube4Maximum.TripleSlab
set_option maxHeartbeats 1500000
variable {a b c t : ℝ}

def critical (a b c N A B C : ℝ) : Prop :=
  b^2*(a*A-N) - a^2*(b*B-N) = 0 ∧
  c^2*(b*B-N) - b^2*(c*C-N) = 0 ∧
  c^2*(a*A-N) - a^2*(c*C-N) = 0

/-- Only the positive vertex contributes. -/
theorem cap (ab : b ≤ a) (bc : c ≤ b) (hc : 0 < c) (hs : 0 < a+b+c-t) :
    let s := a+b+c-t
    critical a b c (s^3) (3*s^2) (3*s^2) (3*s^2) ↔
      (a=b ∧ b=c) ∨ (a=b ∧ (a+c)*s = 3*a*c) ∨
      (b=c ∧ (a+b)*s = 3*a*b) := by
  intro s
  have pos : 0 < s := hs
  have factor (x y : ℝ) :
      y^2*(x*(3*s^2)-s^3)-x^2*(y*(3*s^2)-s^3) = 0 ↔
      x=y ∨ (x+y)*s = 3*x*y := by
    rw [show y^2*(x*(3*s^2)-s^3)-x^2*(y*(3*s^2)-s^3) =
      (x-y)*((x+y)*s-3*x*y)*s^2 by ring]
    simp [pos.ne',sub_eq_zero]
  rw [critical, factor, factor, factor]
  constructor
  · rintro ⟨h,k,l⟩
    rcases h with rfl | h
    · tauto
    rcases k with rfl | k
    · tauto
    have e : (a-c)*s = 3*b*(a-c) := by nlinarith only [h,k]
    rcases eq_or_ne a c with rfl|ne
    · exact Or.inl ⟨by linarith,by linarith⟩
    have u : s = 3*b := mul_right_cancel₀ (sub_ne_zero.mpr ne) (by linarith)
    rw [u] at k
    nlinarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> tauto

/-- Two active signs. The exceptional stationary family is flat at t²=2/3. -/
theorem pair (hc : 0 < c) (hn : a^2+b^2+c^2=1) :
    let u := a+b-t
    critical a b c (2*c*(3*u^2+c^2)) (12*c*u) (12*c*u) (6*(u^2+c^2)) ↔
      (a=b ∧ b^2-c^2=3*(a-t)^2) ∨ (2*(a+b)=3*t ∧ 3*t^2=2) := by
  intro u
  have reduce (x y : ℝ) (eq : u=x+y-t) :
      c^2*(x*(12*c*u)-2*c*(3*u^2+c^2))-x^2*(c*(6*(u^2+c^2))-2*c*(3*u^2+c^2)) = 0 ↔
      x^2-c^2=3*(y-t)^2 := by
    rw [eq]
    apply Iff.trans (b := 2*c^3*((x^2-c^2)-3*(y-t)^2)=0)
    · ring_nf
    rw [mul_eq_zero_iff_left (by positivity),sub_eq_zero]
  rw [critical, reduce b a (by unfold u;ring), reduce a b rfl]
  have eq : b^2*(a*(12*c*u)-2*c*(3*u^2+c^2)) - a^2*(b*(12*c*u)-2*c*(3*u^2+c^2)) =
      2*c*(a-b)*((a+b)*(3*u^2+c^2)-6*a*b*u) := by unfold u; ring
  rw [eq]
  constructor
  · rintro ⟨_,hb,ha⟩
    have e : (a-b)*(2*(a+b)-3*t)=0 := by nlinarith only [ha,hb]
    rcases mul_eq_zero.mp e with h|h
    · exact .inl ⟨sub_eq_zero.mp h,hb⟩
    have q := sub_eq_zero.mp h
    refine .inr ⟨q,?_⟩
    have z : b = 3*t/2-a := by linarith
    rw [z] at hn hb
    nlinarith
  · rintro (⟨rfl,h⟩|⟨q,k⟩)
    · simp [h]
    have e : b = 3*t/2-a := by linarith
    rw [e] at hn
    unfold u
    rw [e]
    refine ⟨?_,by nlinarith,by nlinarith⟩
    have h : (a+(3*t/2-a))*(3*(a+(3*t/2-a)-t)^2+c^2)-6*a*(3*t/2-a)*(a+(3*t/2-a)-t)=0 := by
      linear_combination (3*t/2)*hn - (3*t/4)*k
    rw [h,mul_zero]

theorem flat_value (ab : b ≤ a) (bc : c ≤ b) (hc : 0 < c) (hn : a^2+b^2+c^2=1)
    (lo : a-b+c ≤ t) (hi : t ≤ a+b-c) (q : 2*(a+b)=3*t) (k : 3*t^2=2) :
    slabAt ![a,b,c,0] t = 5/6 := by
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have gap := slab_pair_gap a b c 0 t ab bc hc.le le_rfl (by simpa using hn) hb
    (by simpa using lo) (by simpa using hi)
  rw [show (a+b)*t=1 by nlinarith,show t^2=2/3 by linarith] at gap
  apply mul_left_cancel₀ (show 4*a*b ≠ 0 by positivity)
  linarith

/-- Three active signs. If b≠c the first equation fixes the offset. -/
theorem corner (hb : 0 < b) (hh : 0 < b+c-a+t) :
    let h := b+c-a+t
    critical a b c (24*b*c*(a-t)+h^3) (24*b*c-3*h^2)
      (24*c*(a-t)+3*h^2) (24*b*(a-t)+3*h^2) ↔
    (b=c ∨ (b+c)*h=3*b*c) ∧ b^2*(24*b*c*t-3*a*h^2-h^3)=a^2*h^2*(3*b-h) := by
  intro h
  let N := 24*b*c*(a-t)+h^3
  let A := 24*b*c-3*h^2
  let B := 24*c*(a-t)+3*h^2
  let C := 24*b*(a-t)+3*h^2
  have e₁ : b^2*(a*A-N)-a^2*(b*B-N) =
      b^2*(24*b*c*t-3*a*h^2-h^3)-a^2*h^2*(3*b-h) := by unfold A B N; ring
  have e₂ : c^2*(b*B-N)-b^2*(c*C-N) = (b-c)*((b+c)*h-3*b*c)*h^2 := by
    unfold B C N; ring
  change critical a b c N A B C ↔ _
  rw [critical,e₁,e₂,mul_eq_zero_iff_right (pow_ne_zero 2 hh.ne'),mul_eq_zero,
    sub_eq_zero,sub_eq_zero,sub_eq_zero]
  constructor
  · exact fun p => ⟨p.2.1,p.1⟩
  rintro ⟨k,l⟩
  refine ⟨l,k,?_⟩
  have f : b^2*(a*A-N)-a^2*(b*B-N) = 0 := by rw [e₁, l, sub_self]
  have g : c^2*(b*B-N)-b^2*(c*C-N) = 0 := by
    rw [e₂]
    rcases k with k|k <;> rw [k] <;> ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
  linear_combination c^2*f + a^2*g

/-- Four active signs force the leading pair to tie. -/
theorem central (ab : b ≤ a) (bc : c ≤ b) (hc : 0 < c) (ht : 0 < t) :
    let N := 24*a*b*c+2*t*(3*(a^2+b^2+c^2)-6*(a*b+a*c+b*c)+t^2)
    critical a b c N (24*b*c+12*t*(a-b-c)) (24*a*c+12*t*(b-a-c))
      (24*a*b+12*t*(c-a-b)) ↔ a=b ∧ (b=c ∨ (b+c)*t^2=3*c^2*(b-c)) := by
  intro N
  have e (x y z : ℝ) (h : N=24*x*y*z+2*t*(3*(x^2+y^2+z^2)-6*(x*y+x*z+y*z)+t^2)) :
      y^2*(x*(24*y*z+12*t*(x-y-z))-N)-x^2*(y*(24*x*z+12*t*(y-x-z))-N)=0 ↔
      x=y ∨ (x+y)*(3*(x+y-z)^2+t^2) = 6*x*y*(x+y-z) := by
    apply Iff.trans (b := 2*t*((x-y)*((x+y)*(3*(x+y-z)^2+t^2)-6*x*y*(x+y-z)))=0)
    · rw [h]; ring_nf
    rw [mul_eq_zero_iff_left (by positivity),mul_eq_zero,sub_eq_zero,sub_eq_zero]
  rw [critical,e a b c rfl]
  have same : (a=b ∨ (a+b)*(3*(a+b-c)^2+t^2)=6*a*b*(a+b-c)) ↔ a=b := by
    refine or_iff_left_of_imp ?_
    intro h
    have p : 0 ≤ (a+b)*(a+b-c)-2*a*b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ a by linarith),
        mul_nonneg (sub_nonneg.mpr bc) (show 0 ≤ a+b by linarith)]
    have q := mul_nonneg p (show 0 ≤ a+b-c by linarith)
    nlinarith only [h,q,mul_pos (show 0 < a+b by linarith) (pow_pos ht 2)]
  rw [same]
  apply and_congr_right
  intro he
  subst a
  have u := e b c b (by unfold N; ring)
  rw [show 24*c*b+12*t*(b-c-b)=24*b*c+12*t*(b-b-c) by ring] at u
  rw [and_self,u,add_sub_cancel_left]
  apply or_congr_right
  constructor <;> intro p <;> nlinarith only [p]

theorem plateau (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    ¬critical a b c (24*b*c*(a-t)) (24*b*c) (24*c*(a-t)) (24*b*(a-t)) := by
  intro h
  have pos : 0 < 24*b^3*c*t := by positivity
  nlinarith only [h.1,pos]

#print axioms plateau
#print axioms cap
#print axioms pair
#print axioms flat_value
#print axioms corner
#print axioms central

/-- A flat family of stationary points need not lie on either envelope.
The axis is below it, while the equal triple is strictly above. -/
theorem bracket (ht : 0 < t) (k : 3*t^2=2) (ha : 0 < a) (n : 3*a^2=1) :
    unitNormal ![a,a,a,0] ∧ slabAt ![1,0,0,0] t < 5/6 ∧ 5/6 < slabAt ![a,a,a,0] t := by
  have hn : a^2+a^2+a^2+(0:ℝ)^2=1 := by linarith
  have hx : unitNormal ![a,a,a,0] := by rw [unitNormal, Fin.sum_univ_four]; exact hn
  refine ⟨hx,?_,?_⟩
  · rw [slab_plateau 1 0 0 0 t zero_le_one le_rfl le_rfl le_rfl (by norm_num) ht.le (by nlinarith)]
    nlinarith
  have lo : a ≤ t := by nlinarith
  have hi : t ≤ 3*a := by nlinarith
  let f := volumeAt ![a,a,a,0]
  have e : slabAt ![a,a,a,0] t = slabAt ![a,a,a,0] a + ∫ s in a..t, f s := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (volumeAt_intervalIntegrable _ hx ha.le)
      ((volumeAt_intervalIntegrable _ hx ha.le).symm.trans
        (volumeAt_intervalIntegrable _ hx ht.le))).symm
  have p : (∫ s in a..t, f s) = (-(3*a-t)^3+(2*a)^3)/(24*a^3) := by
    have form (s : ℝ) (hs : s ∈ Set.uIcc a t) : f s = (3*a-s)^2/(8*a^3) := by
      rw [Set.uIcc_of_le lo] at hs
      unfold f
      rw [volumeAt_graph _ _ hx, mag_of_sorted _ le_rfl le_rfl ha.le le_rfl,
        show graphAt (![a,a,a,0] 0) (![a,a,a,0] 1) (![a,a,a,0] 2) (![a,a,a,0] 3) s =
          graphAt a a a 0 s from rfl, TripleSection.formula _ _ _ _ ha ha ha]
      have := hs.1
      have := hs.2
      unfold ramp
      rw [max_eq_left (by linarith)]
      repeat' rw [max_eq_right (by linarith)]
      ring_nf
    have deriv (s : ℝ) : HasDerivAt (fun x => -(3*a-x)^3/(24*a^3)) ((3*a-s)^2/(8*a^3)) s := by
      convert ((((hasDerivAt_id' s).const_sub (3*a)).pow 3).neg.div_const (24*a^3)) using 1
      ring
    rw [intervalIntegral.integral_congr form, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => deriv s) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [e,p,slab_chamber a a a 0 a le_rfl le_rfl ha.le le_rfl hn ha (by linarith) (by linarith)]
  have gap : (3*a-t)^3 < 4*a^3 := by
    have h : 41*a < 29*t := by nlinarith
    have pos := mul_pos (sq_pos_of_pos ha) (sub_pos.mpr h)
    nlinarith only [pos,congrArg (fun z => z*(9*a-t)) (show t^2=2*a^2 by linarith)]
  field_simp
  nlinarith
#print axioms bracket

end Cube4Maximum.TripleSlab
