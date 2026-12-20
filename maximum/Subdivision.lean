import Std

/- Soundness of edge subdivision and polar-form tests over an ordered field. -/
namespace Cube4Maximum.Subdivision
open Lean.Grind
set_option maxHeartbeats 1200000

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
abbrev Point (R : Type) := Fin 5 → R
def zero : Point R := fun _ => 0
def add (x y : Point R) : Point R := fun k => x k + y k
def scale (a : R) (x : Point R) : Point R := fun k => a * x k

def InCone : List (Point R) → Point R → Prop
  | [], x => x = zero
  | v::vs, x => ∃ t : R, 0 ≤ t ∧ ∃ r, InCone vs r ∧ x = add (scale t v) r

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem swap (u v : Point R) (vs : List (Point R)) (x : Point R) :
    InCone (u::v::vs) x → InCone (v::u::vs) x := by
  simp only [InCone]
  rintro ⟨a,ha,_,⟨b,hb,r,hr,rfl⟩,rfl⟩
  refine ⟨b,hb,_,⟨a,ha,r,hr,rfl⟩,?_⟩
  funext k
  simp only [add,scale]
  grind

theorem edge (u v : Point R) (vs : List (Point R)) (x : Point R)
    (p q : R) (hp : 0 < p) (hq : 0 < q) (hx : InCone (u::v::vs) x) :
    let w := add (scale p u) (scale q v)
    InCone (u::w::vs) x ∨ InCone (w::v::vs) x := by
  simp only [InCone] at hx ⊢
  rcases hx with ⟨a,ha,_,⟨b,hb,r,hr,rfl⟩,rfl⟩
  have ipa := Field.IsOrdered.inv_pos_iff.mpr hp
  have iqb := Field.IsOrdered.inv_pos_iff.mpr hq
  have e1 := Field.inv_mul_cancel (show p ≠ 0 by grind)
  have e2 := Field.inv_mul_cancel (show q ≠ 0 by grind)
  by_cases h : b*q⁻¹ ≤ a*p⁻¹
  · have h1 := OrderedRing.mul_nonneg (show 0 ≤ a*p⁻¹-b*q⁻¹ by grind) (show 0 ≤ p by grind)
    have h2 := congrArg (fun z : R => a*z) e1
    left
    refine ⟨a-b*q⁻¹*p,by grind,_,⟨b*q⁻¹,OrderedRing.mul_nonneg hb (by grind),r,hr,rfl⟩,?_⟩
    funext k
    simp only [add,scale]
    have he := congrArg (fun z : R => b*v k*z) e2
    grind
  · have h1 := OrderedRing.mul_nonneg (show 0 ≤ b*q⁻¹-a*p⁻¹ by grind) (show 0 ≤ q by grind)
    have h2 := congrArg (fun z : R => b*z) e2
    right
    refine ⟨a*p⁻¹,OrderedRing.mul_nonneg ha (by grind),_,⟨b-a*p⁻¹*q,by grind,r,hr,rfl⟩,?_⟩
    funext k
    simp only [add,scale]
    have he := congrArg (fun z : R => a*u k*z) e1
    grind

def Linear (f : Point R → R) : Prop :=
  f zero = 0 ∧ ∀ (t : R) (v r : Point R), f (add (scale t v) r) = t * f v + f r

def Sign (strict : Bool) (z : R) := 0 ≤ z ∧ (strict = true → 0 < z)

theorem extend (f : Point R → R) (hf : Linear f) (s : Bool)
    (vs : List (Point R)) (hs : ∀ v ∈ vs, Sign s (f v)) (x : Point R)
    (hx : InCone vs x) (hne : x ≠ zero) : Sign s (f x) := by
  induction vs generalizing x with
  | nil => exact False.elim (hne hx)
  | cons v vs ih =>
    simp only [InCone] at hx
    rcases hx with ⟨t,ht,r,hr,rfl⟩
    have hv := hs v (by simp)
    have htr := OrderedRing.mul_nonneg ht hv.1
    rw [hf.2]
    have hr' : 0 ≤ f r := by
      by_cases h : r = zero
      · rw [h,hf.1]; grind
      exact (ih (fun z hz => hs z (by simp [hz])) r hr h).1
    constructor
    · grind
    intro h
    by_cases h0 : t = 0
    · have hn : r ≠ zero := by
        intro hh
        apply hne
        funext k
        simp only [add,scale,hh,h0,zero]
        grind
      have := (ih (fun z hz => hs z (by simp [hz])) r hr hn).2 h
      grind
    have := OrderedRing.mul_pos (show 0 < t by grind) (hv.2 h)
    grind

abbrev Polar (R : Type) := Point R → Point R → Point R → Point R → R
def Multilinear (F : Polar R) : Prop :=
  ∀ a b c, Linear (fun x => F x a b c) ∧ Linear (fun x => F a x b c) ∧
    Linear (fun x => F a b x c) ∧ Linear (fun x => F a b c x)

theorem polar_sound (F : Polar R) (hf : Multilinear F) (s : Bool)
    (vs : List (Point R))
    (h : ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs, ∀ d ∈ vs, Sign s (F a b c d))
    (x : Point R) (hx : InCone vs x) (hn : x ≠ zero) : Sign s (F x x x x) := by
  apply extend _ (hf x x x).1 s vs _ x hx hn
  intro a ha
  apply extend _ (hf a x x).2.1 s vs _ x hx hn
  intro b hb
  apply extend _ (hf a b x).2.2.1 s vs _ x hx hn
  intro c hc
  exact extend _ (hf a b c).2.2.2 s vs (h a ha b hb c hc) x hx hn

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem permute {vs ws : List (Point R)} (h : vs.Perm ws) (x : Point R)
    (hx : InCone vs x) : InCone ws x := by
  induction h generalizing x with
  | nil => exact hx
  | cons v _ ih =>
    rcases (show ∃ t : R, 0 ≤ t ∧ ∃ r, InCone _ r ∧ x = add (scale t v) r from hx)
      with ⟨t,ht,r,hr,he⟩
    exact ⟨t,ht,r,ih r hr,he⟩
  | swap => exact swap _ _ _ _ hx
  | trans _ _ i j => exact j x (i x hx)

inductive Test (R : Type)
  | positive | negative | lower (multiplier : R)

inductive Tree (R : Type)
  | leaf (test : Test R)
  | branch (i j : Nat) (p q : R) (left right : Tree R)

def pull (n : Nat) (vs : List (Point R)) := vs.drop n ++ vs.take n

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] [Field R] [LE R] in
theorem pull_perm (n : Nat) (vs : List (Point R)) : vs.Perm (pull n vs) := by
  unfold pull
  have h : (vs.take n ++ vs.drop n).Perm (vs.drop n ++ vs.take n) := List.perm_append_comm
  rw [List.take_append_drop] at h
  exact h

def strictTest : Test R → Bool
  | .lower _ => false
  | _ => true

variable [DecidableLE R] [DecidableLT R]

def verify (forms : Test R → Polar R) : Tree R → List (Point R) → Bool
  | .leaf tag, vs =>
    vs.all fun a => vs.all fun b => vs.all fun c => vs.all fun d =>
      let z := forms tag a b c d
      decide (0 ≤ z) && (!strictTest tag || decide (0 < z))
  | .branch i j p q l r, vs =>
    match pull i vs with
    | [] => false
    | u::us =>
      match pull j us with
      | [] => false
      | v::rest =>
        let w := add (scale p u) (scale q v)
        decide (0 < p) && decide (0 < q) &&
          verify forms l (u::w::rest) && verify forms r (w::v::rest)

theorem sound (forms : Test R → Polar R)
    (linear : ∀ tag, Multilinear (forms tag))
    (goal : Point R → Prop)
    (leaf : ∀ tag x, Sign (strictTest tag) (forms tag x x x x) → goal x)
    (tree : Tree R) (vs : List (Point R)) (ok : verify forms tree vs = true)
    (x : Point R) (hx : InCone vs x) (hn : x ≠ zero) : goal x := by
  induction tree generalizing vs with
  | leaf tag =>
    apply leaf tag x
    apply polar_sound _ (linear tag) _ vs _ x hx hn
    simp only [verify,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.or_eq_true] at ok
    intro a ha b hb c hc d hd
    have hh := ok a ha b hb c hc d hd
    exact ⟨hh.1,fun ht => hh.2.resolve_left (by simp [ht])⟩
  | branch i j p q l r il ir =>
    rw [verify] at ok
    have h := permute (pull_perm i vs) x hx
    split at ok <;> rename_i he
    · contradiction
    rename_i u us
    rw [he] at h
    have hp := permute (List.Perm.cons u (pull_perm j us)) x h
    split at ok <;> rename_i he'
    · contradiction
    rename_i v rest
    rw [he'] at hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases edge u v rest x p q ok.1.1.1 ok.1.1.2 hp with hleft | hright
    · exact il _ ok.1.2 hleft
    · exact ir _ ok.2 hright
#print axioms sound

-- At a feasible point the excluded polynomial and multiplier vanish.
theorem bound (forms : Test R → Polar R)
    (linear : ∀ tag, Multilinear (forms tag))
    (P H : Point R → R)
    (diagonal : ∀ x, H x = 0 →
      forms .positive x x x x = 0 ∧ forms .negative x x x x = 0 ∧
      ∀ k, forms (.lower k) x x x x = P x)
    (tree : Tree R) (vs : List (Point R)) (ok : verify forms tree vs = true)
    (x : Point R) (hx : InCone vs x) (hn : x ≠ zero) (eq : H x = 0) :
    0 ≤ P x := by
  refine sound forms linear (fun y => H y = 0 → 0 ≤ P y) ?_ tree vs ok x hx hn eq
  intro tag y h hy
  obtain ⟨hp,hm,hl⟩ := diagonal y hy
  cases tag with
  | positive =>
    have ht := h.2 rfl
    rw [hp] at ht
    grind
  | negative =>
    have ht := h.2 rfl
    rw [hm] at ht
    grind
  | lower k =>
    rw [← hl k]
    exact h.1

#print axioms bound
end Cube4Maximum.Subdivision
