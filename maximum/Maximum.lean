import Std
public section

namespace Cube4Maximum
open Lean.Grind
set_option maxHeartbeats 4000000

variable {R : Type} [CommRing R]

def Q (u s : R) :=
  3+3*u-6*u^2+7*u^3+u^4 + (-9-9*u+3*u^2-9*u^3)*s +
    (9+9*u+3*u^2)*s^2 - 3*(1+u)*s^3

-- r = 3+u², s = t√r. After clearing denominators, r ds/du = us.
theorem derivative_numerator (u s : R) :
    let r := 3+u^2
    let N := (3+u-s)^3-(3-u-s)^3-3*(1+u-s)^3
    let D := 3*(3+u-s)^2*(r-u*s) - 3*(3-u-s)^2*(-r-u*s) - 9*(1+u-s)^2*(r-u*s)
    u*D-3*N = 3*(1-u)*Q u s := by
  unfold Q
  grind

def poly (u : R) : R :=
  -4710135234401*u^8 + 22399285811198*u^7 + 15061168045990*u^6
  -57518827699218*u^5 + 66651588321564*u^4 -11288483097654*u^3
  -37338612627654*u^2 + 8584716902346*u + 4292358451173

def A (u : R) : R := 10000*(3+3*u-6*u^2+7*u^3+u^4) + (9+9*u+3*u^2)*729*(3+u^2)
def B (u : R) : R := 10000*(9+9*u-3*u^2+9*u^3) + 3*(1+u)*729*(3+u^2)

theorem elimination (u : R) :
    10000*A u^2 - 729*(3+u^2)*B u^2 = poly u := by
  unfold A B poly
  grind

theorem reduction (u s : R) (h : 10000*s^2 = 729*(3+u^2)) :
    10000*Q u s = A u - s*B u := by
  have h1 := congrArg (fun v : R => (9+9*u+3*u^2)*v) h
  have h2 := congrArg (fun v : R => 3*(1+u)*s*v) h
  unfold Q A B
  grind

theorem transform (u : R) :
  poly u =
    6133058873344*u^8 -39470713236608*u^7*(1-u)
    -130084713931520*u^6*(1-u)^2 -109732393094784*u^5*(1-u)^3
    +51060166582704*u^4*(1-u)^4 +185330969351376*u^3*(1-u)^5
    +142940442321612*u^2*(1-u)^6 +42923584511730*u*(1-u)^7
    +4292358451173*(1-u)^8 := by
  unfold poly
  grind

theorem bracket :
    0 < poly (53567753/100000000 : Rat) ∧ poly (53567754/100000000 : Rat) < 0 ∧
    poly (89997/100000 : Rat) < 0 ∧ 0 < poly (89998/100000 : Rat) := by decide +kernel

theorem witness_gap :
    120778 * 305613000000 < (369114732629 : Nat) * 100000 := by decide +kernel

def chamber (a b c d t : R) :=
  (a+b+c+d-t)^3 - (-a+b+c+d-t)^3 - (a-b+c+d-t)^3 -
    (a+b-c+d-t)^3 - (a+b+c-d-t)^3

def constantPart (s q d t : R) :=
  let h := s+d-t;
  -2*h^3 + 6*h^2*s - 12*h*q + 8*s^3 - 12*s*(s^2-q) - (s-d-t)^3

theorem fixed_triple (a b c d t : R) :
    chamber a b c d t = constantPart (a+b+c) (a^2+b^2+c^2) d t + 24*a*b*c := by
  unfold chamber constantPart
  grind

#print axioms derivative_numerator
#print axioms reduction
#print axioms elimination
#print axioms transform
#print axioms bracket
#print axioms witness_gap
#print axioms fixed_triple
section
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem third_coordinate (a b c d : R)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hn : a^2 + b^2 + c^2 + d^2 = 1)
    (hw : 100*(a+b-c-d) ≤ 27) : 83 < 200*c := by
  apply Classical.byContradiction
  intro h
  by_cases small : 200*b ≤ 83
  · have p := OrderedRing.mul_nonneg (a := 137-200*a) (b := 137+200*a)
      (by grind) (by grind)
    have q := OrderedRing.mul_nonneg (a := 83-200*c) (b := 83+200*c)
      (by grind) (by grind)
    have r := OrderedRing.mul_nonneg (a := 83-200*d) (b := 83+200*d)
      (by grind) (by grind)
    have t := OrderedRing.mul_nonneg (a := 83-200*b) (b := 83+200*b)
        (by grind) (by grind)
    grind
  have q := OrderedRing.mul_nonneg (a := 83-200*c) (b := 83+200*c) (by grind) (by grind)
  have r := OrderedRing.mul_nonneg (a := 83-200*d) (b := 83+200*d) (by grind) (by grind)
  have s := OrderedRing.mul_nonneg (a := 220-200*a-200*b) (b := 137+200*a)
      (by grind) (by grind)
  have z := OrderedRing.mul_nonneg (a := 200*b-83) (b := 137+200*a-200*b-83)
      (by grind) (by grind)
  grind

theorem multiplier (P H c d x y : R) (hy : 0 < y) (h : H = 0)
    (hc : x * (H*c*d) ≤ y*P) : 0 ≤ P := by
  subst H
  apply Classical.byContradiction
  intro hneg
  have hz := OrderedRing.mul_pos hy (show 0 < -P by grind)
  grind
-- The fixed coordinate is one of the largest three. The remaining
-- triple has product p, with perturbed product q and constant part C.
theorem improves (p q C d F G : R) (hq : 0 < q) (hd : 83 < 200*d)
    (hF : 120778 ≤ 100000*F)
    (old : 48*d*p*F = C+24*p) (newVal : 48*d*q*G = C+24*q)
    (smaller : q < p) : F < G := by
  have hx := OrderedRing.mul_pos (show 0 < 200*d-83 by grind)
    (show 0 < F by grind)
  have hy := OrderedRing.mul_pos (show 0 < p-q by grind)
    (show 0 < 48*d*F-24 by grind)
  have hdq := OrderedRing.mul_pos (show 0 < d by grind) hq
  apply Classical.byContradiction
  intro h
  have hz := OrderedRing.mul_nonneg (show 0 ≤ d*q by grind) (show 0 ≤ F-G by grind)
  grind

-- The two remaining coordinates are real after a small decrease of a.
theorem discriminant (a b c X : R) (ha : X < a) (hb : b < X) (hc : c ≤ b) :
    0 < 2*(a^2+b^2+c^2-X^2)-(a+b+c-X)^2 := by
  have h1 := OrderedRing.mul_pos (show 0 < a-X by grind)
    (show 0 < a+3*X-2*b-2*c by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ b-c by grind) (show 0 ≤ b-c by grind)
  grind
#print axioms discriminant

-- Moving the unique largest coordinate down from a to X decreases the product.
theorem product_drop (a b c X Y Z : R)
    (h : X+Y+Z = a+b+c) (hs : X^2+Y^2+Z^2 = a^2+b^2+c^2)
    (ha : X < a) (hb : b < X) (hc : c ≤ b) : X*Y*Z < a*b*c := by
  have hi : 2*(a*b*c-X*Y*Z) = 2*(a-X)*(X-b)*(X-c) := by
    have he : 2*(X*Y+Y*Z+Z*X) = 2*(a*b+b*c+c*a) := by
      have h2 := congrArg (fun v : R => v^2) h
      grind
    have hm := congrArg (fun v : R => v*X) he
    have hn := congrArg (fun v : R => v*X^2) h
    grind
  have hp := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < a-X by grind)
    (show 0 < X-b by grind)) (show 0 < X-c by grind)
  grind
#print axioms improves
#print axioms product_drop

end
#print axioms third_coordinate
#print axioms multiplier
end Cube4Maximum
