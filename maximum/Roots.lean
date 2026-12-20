import Maximum
namespace Cube4Maximum
open Lean.Grind
set_option maxHeartbeats 4000000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
def zone (upper : Bool) (a b : R) : R :=
  if upper then
    157020841799995257*a^0*b^8
     + 1267204733248268376*a^1*b^7
     + 4149496917186421824*a^2*b^6
     + 6896922547873668096*a^3*b^5
     + 5550526030676054016*a^4*b^4
     + 653349917782966272*a^5*b^3
     - 2402554446571110400*a^6*b^2
     - 1764928712272248832*a^7*b^1
     - 401936146323472384*a^8*b^0
  else
    281304003456073728*a^0*b^8
     + 2672388032832700416*a^1*b^7
     + 9453753517153001472*a^2*b^6
     + 16043292626287491072*a^3*b^5
     + 13634548616797737984*a^4*b^4
     + 4505248783393446528*a^5*b^3
     - 1245611788221127968*a^6*b^2
     - 1223052737855043096*a^7*b^1
     - 157020841799995257*a^8*b^0

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem zone_ident (u : R) :
    zone false (4*u) (3-4*u) = 12^8 * poly u ∧
    zone true (4*u-3) (4-4*u) = -(4^8 * poly u) := by
  unfold zone poly
  grind

theorem pp {x : R} (h : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

theorem pd {x y : R} (h : 0 < x) (h' : x < y) (n : Nat) : 0 < y^(n+1)-x^(n+1) := by
  induction n with
  | zero => grind
  | succ n ih =>
    have h1 := OrderedRing.mul_pos ih (show 0 < y by grind)
    have h2 := OrderedRing.mul_pos (pp h (n+1)) (show 0 < y-x by grind)
    rw [Semiring.pow_succ,Semiring.pow_succ x (n+1)]
    grind

theorem zone_cross (a b c d : R) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a*d < b*c) (upper : Bool) :
    zone upper a b*c^6*d^2 > zone upper c d*a^6*b^2 := by
  have h0 := OrderedRing.mul_pos ha hd
  have h1 := OrderedRing.mul_pos ha hc
  have h2 := OrderedRing.mul_pos hb hd
  have p0 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 0) (pp h2 2)) (pd h0 h 5)
  have p1 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 1) (pp h2 2)) (pd h0 h 4)
  have p2 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 2) (pp h2 2)) (pd h0 h 3)
  have p3 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 3) (pp h2 2)) (pd h0 h 2)
  have p4 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 4) (pp h2 2)) (pd h0 h 1)
  have p5 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 5) (pp h2 2)) (pd h0 h 0)
  have p7 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 6) (pp h2 1)) (pd h0 h 0)
  have p8 := OrderedRing.mul_pos (OrderedRing.mul_pos (pp h1 6) (pp h2 0)) (pd h0 h 1)
  cases upper <;> unfold zone <;> grind

theorem lower_cross (u v : R) (hu : 0 < u) (hv : 4*v < 3) (hlt : u < v)
    (h : poly u ≤ 0) : poly v < 0 := by
  have he := zone_cross (4*u) (3-4*u) (4*v) (3-4*v)
    (by grind) (by grind) (by grind) (by grind) (by grind) false
  rw [(zone_ident u).1,(zone_ident v).1] at he
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ -poly u by grind)
    (show 0 ≤ (4*v)^6*(3-4*v)^2 from by
      have := OrderedRing.mul_pos (pp (show 0 < 4*v by grind) 6) (pp (show 0 < 3-4*v by grind) 2)
      grind)
  apply Classical.byContradiction
  intro hn
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ poly v by grind)
    (show 0 ≤ (4*u)^6*(3-4*u)^2 from by
      have := OrderedRing.mul_pos (pp (show 0 < 4*u by grind) 6) (pp (show 0 < 3-4*u by grind) 2)
      grind)
  grind

theorem upper_cross (u v : R) (hu : 3 < 4*u) (hv : v < 1) (hlt : u < v)
    (h : 0 ≤ poly u) : 0 < poly v := by
  have he := zone_cross (4*u-3) (4-4*u) (4*v-3) (4-4*v)
    (by grind) (by grind) (by grind) (by grind) (by grind) true
  rw [(zone_ident u).2,(zone_ident v).2] at he
  have h1 := OrderedRing.mul_nonneg h
    (show 0 ≤ (4*v-3)^6*(4-4*v)^2 from by
      have := OrderedRing.mul_pos (pp (show 0 < 4*v-3 by grind) 6) (pp (show 0 < 4-4*v by grind) 2)
      grind)
  apply Classical.byContradiction
  intro hn
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ -poly v by grind)
    (show 0 ≤ (4*u-3)^6*(4-4*u)^2 from by
      have := OrderedRing.mul_pos (pp (show 0 < 4*u-3 by grind) 6) (pp (show 0 < 4-4*u by grind) 2)
      grind)
  grind

theorem middle (u : R) (hu : 4*u = 3) : poly u < 0 := by
  have h := (zone_ident u).1
  rw [hu] at h
  unfold zone at h
  grind

theorem root_signs (a b u : R) (ha : poly a = 0) (hb : poly b = 0)
    (a0 : 0 < a) (a1 : 4*a < 3) (b0 : 3 < 4*b) (b1 : b < 1)
    (hu : 0 < u) (hu' : u < 1) :
    (u < a → 0 < poly u) ∧ (a < u → u < b → poly u < 0) ∧
    (b < u → 0 < poly u) ∧ (poly u = 0 → u = a ∨ u = b) := by
  have h1 : u < a → 0 < poly u := by
    intro lt
    apply Classical.byContradiction
    intro hn
    have := lower_cross u a hu a1 lt (by grind)
    grind
  have h2 : a < u → u < b → poly u < 0 := by
    intro l r
    by_cases h : 4*u < 3
    · exact lower_cross a u a0 h l (by grind)
    by_cases he : 4*u = 3
    · exact middle u he
    apply Classical.byContradiction
    intro hn
    have := upper_cross u b (by grind) b1 r (by grind)
    grind
  have h3 : b < u → 0 < poly u := fun lt => upper_cross b u b0 hu' lt (by grind)
  exact ⟨h1,h2,h3,by grind⟩


theorem factor_sign (u s : R) (hu : 0 < u) (h1 : u < 1) (hs : 0 < s)
    (he : 10000*s^2 = 729*(3+u^2)) :
    (0 < Q u s ↔ 0 < poly u) ∧ (Q u s < 0 ↔ poly u < 0) ∧
    (Q u s = 0 ↔ poly u = 0) := by
  have h2 := pp hu 2
  have h3 := pp hu 3
  have h4 := pp hu 4
  have h5 := OrderedRing.mul_pos hu (show 0 < 1-u by grind)
  have hap := OrderedRing.mul_pos (show 0 < 9+9*u+3*u^2 by grind)
    (show 0 < 3+u^2 by grind)
  have hbp := OrderedRing.mul_pos (show 0 < 1+u by grind) (show 0 < 3+u^2 by grind)
  have ha : 0 < A u := by unfold A; grind
  have hb : 0 < B u := by unfold B; grind
  have hsb := OrderedRing.mul_pos hs hb
  have hp : 0 < A u + s*B u := by grind
  have hprod : poly u = 100000000 * Q u s * (A u + s*B u) := by
    have hh := congrArg (fun z : R => z*(A u + s*B u)) (reduction u s he)
    have hh' := congrArg (fun z : R => z*B u^2) he
    have := elimination u
    grind
  have hpos : 0 < Q u s → 0 < poly u := by
    intro hh
    have := OrderedRing.mul_pos hh hp
    grind
  have hneg : Q u s < 0 → poly u < 0 := by
    intro hh
    have := OrderedRing.mul_pos (show 0 < -Q u s by grind) hp
    grind
  have hzero : Q u s = 0 → poly u = 0 := by
    intro hh
    rw [hh] at hprod
    grind
  grind

#print axioms root_signs
#print axioms factor_sign
end Cube4Maximum
