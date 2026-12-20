import Subdivision
namespace Cube4Maximum.Subdivision
open Lean.Grind
set_option maxHeartbeats 2000000
variable {R : Type} [Field R]
def pair {R : Type} [CommRing R] (f : Polar R) : Polar R := fun a b c d => f a b c d + f b a c d
def triple {R : Type} [CommRing R] (f : Polar R) : Polar R := fun a b c d =>
  pair f a b c d + pair f b c a d + pair f c a b d
def symm4 {R : Type} [CommRing R] (f : Polar R) : Polar R := fun a b c d =>
  triple f a b c d + triple f b c d a + triple f c d a b + triple f d a b c

theorem Linear.plus {f g : Point R → R} (hf : Linear f) (hg : Linear g) :
    Linear (fun x => f x + g x) := by
  simp only [Linear,hf.1,hg.1,hf.2,hg.2]
  grind

theorem ml_pair {f : Polar R} (h : Multilinear f) : Multilinear (pair f) := by
  intro a b c
  exact ⟨(h a b c).1.plus (h a b c).2.1,(h a b c).2.1.plus (h a b c).1,
    (h a b c).2.2.1.plus (h b a c).2.2.1,(h a b c).2.2.2.plus (h b a c).2.2.2⟩

theorem ml_triple {f : Polar R} (hf : Multilinear f) : Multilinear (triple f) := by
  have h := ml_pair hf
  intro a b c
  exact ⟨((h a b c).1.plus (h a b c).2.2.1).plus (h b a c).2.1,
    ((h a b c).2.1.plus (h b a c).1).plus (h b a c).2.2.1,
    ((h a b c).2.2.1.plus (h b a c).2.1).plus (h a b c).1,
    ((h a b c).2.2.2.plus (h b c a).2.2.2).plus (h c a b).2.2.2⟩

theorem ml_symm {f : Polar R} (hf : Multilinear f) : Multilinear (symm4 f) := by
  have h := ml_triple hf
  intro a b c
  exact ⟨(((h a b c).1.plus (h a b c).2.2.2).plus (h b c a).2.2.1).plus (h c a b).2.1,
    (((h a b c).2.1.plus (h b c a).1).plus (h b c a).2.2.2).plus (h c a b).2.2.1,
    (((h a b c).2.2.1.plus (h b c a).2.1).plus (h c a b).1).plus (h c a b).2.2.2,
    (((h a b c).2.2.2.plus (h b c a).2.2.1).plus (h c a b).2.1).plus (h a b c).1⟩

theorem diag (f : Polar R) (x : Point R) : symm4 f x x x x = 24 * f x x x x := by
  unfold symm4 triple pair
  grind

def H {R : Type} [CommRing R] (a b : Point R) : R :=
  10000*a 4*b 4 - 729*(a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3)

def wall {R : Type} [CommRing R] (s x : Point R) : R := s 0*x 0 + s 1*x 1 + s 2*x 2 + s 3*x 3 - x 4
def term {R : Type} [CommRing R] (s : Point R) : Polar R := fun a b c d =>
  s 0*s 1*s 2*s 3 * a 4 * wall s b * wall s c * wall s d

def num {R : Type} [CommRing R] : List (Point R) → Polar R
  | [] => fun _ _ _ _ => 0
  | s::ss => fun a b c d => term s a b c d + num ss a b c d

theorem ml_term (s : Point R) : Multilinear (term s) := by
  intro a b c
  have hw : Linear (wall s) := by simp only [Linear,wall,zero,scale,add]; grind
  simp only [Linear,term,hw.1,hw.2,zero,scale,add]
  grind

theorem ml_num (ss : List (Point R)) : Multilinear (num ss) := by
  induction ss with
  | nil => intro a b c; simp only [Linear,num]; grind
  | cons s ss ih =>
    intro a b c
    obtain ⟨a1,b1,c1,d1⟩ := ml_term s a b c
    obtain ⟨a2,b2,c2,d2⟩ := ih a b c
    exact ⟨a1.plus a2,b1.plus b2,c1.plus c2,d1.plus d2⟩

def base (tag : Test R) : Polar R := fun a b c d =>
  match tag with
  | .positive => H a b * c 0 * d 0
  | .negative => -(H a b * c 0 * d 0)
  | .lower k => 48*27*120778*a 0*b 1*c 2*d 3 - k*H a b*c 2*d 3

def raw (ss : List (Point R)) (tag : Test R) : Polar R :=
  match tag with
  | .lower k => fun a b c d => base (.lower k) a b c d + (-10000000)*num ss a b c d
  | _ => base tag

def forms (ss : List (Point R)) (tag : Test R) := symm4 (raw ss tag)

theorem ml_base (tag : Test R) : Multilinear (base tag) := by
  intro a b c
  cases tag <;> simp only [base,Linear,H,scale,add,zero] <;> grind

theorem Linear.times {f : Point R → R} (hf : Linear f) (k : R) :
    Linear (fun x => k*f x) := by
  simp only [Linear,hf.1,hf.2]
  grind

theorem ml_forms (ss : List (Point R)) (tag : Test R) : Multilinear (forms ss tag) := by
  apply ml_symm
  cases tag with
  | positive => exact ml_base .positive
  | negative => exact ml_base .negative
  | lower k =>
    intro a b c
    obtain ⟨u,v,w,z⟩ := ml_base (.lower k) a b c
    obtain ⟨i,j,l,m⟩ := ml_num ss a b c
    exact ⟨u.plus (i.times _),v.plus (j.times _),w.plus (l.times _),z.plus (m.times _)⟩

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    [DecidableLE R] [DecidableLT R]

theorem cube_bound (ss : List (Point R)) (tree : Tree R) (vs : List (Point R))
    (ok : verify (forms ss) tree vs = true) (x : Point R) (hx : InCone vs x)
    (hn : x ≠ zero) (eq : H x x = 0) :
    10000000 * num ss x x x x ≤ 48*27*120778*x 0*x 1*x 2*x 3 := by
  let P := fun y : Point R => 24*(48*27*120778*y 0*y 1*y 2*y 3-10000000*num ss y y y y)
  have hp : 0 ≤ P x := by
    refine bound (forms ss) (ml_forms ss) P (fun y => H y y) ?_ tree vs ok x hx hn eq
    intro y hy
    simp only [forms,diag,raw,base,hy,P]
    grind
  unfold P at hp
  grind
#print axioms cube_bound
end Cube4Maximum.Subdivision
