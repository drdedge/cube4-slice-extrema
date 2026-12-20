import Quartic

namespace Cube4Maximum.Subdivision
open Lean.Grind
variable {V : Type}

def two (f : V → V → Bool) : List V → Bool
  | [] => true
  | v::vs => (v::vs).all (f v) && two f vs

def three (f : V → V → V → Bool) : List V → Bool
  | [] => true
  | v::vs => two (f v) (v::vs) && three f vs

def four (f : V → V → V → V → Bool) : List V → Bool
  | [] => true
  | v::vs => three (f v) (v::vs) && four f vs

theorem two_all (f : V → V → Bool) (sw : ∀ a b, f a b = f b a)
    (vs : List V) (ok : two f vs = true) : ∀ a ∈ vs, ∀ b ∈ vs, f a b = true := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [two,Bool.and_eq_true,List.all_eq_true] at ok
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ok.1 b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [sw]; exact ok.1 a (by simp [ha])
    exact ih ok.2 a ha b hb

theorem three_all (f : V → V → V → Bool)
    (s1 : ∀ a b c, f a b c = f b a c)
    (s2 : ∀ a b c, f a b c = f a c b)
    (vs : List V) (ok : three f vs = true) :
    ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs, f a b c = true := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [three,Bool.and_eq_true] at ok
    have h := two_all _ (s2 v) _ ok.1
    intro a ha b hb c hc
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h b hb c hc
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [s1]; exact h a (by simp [ha]) c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [s2,s1]; exact h a (by simp [ha]) b (by simp [hb])
    exact ih ok.2 a ha b hb c hc

theorem four_all (f : V → V → V → V → Bool)
    (s1 : ∀ a b c d, f a b c d = f b a c d)
    (s2 : ∀ a b c d, f a b c d = f a c b d)
    (s3 : ∀ a b c d, f a b c d = f a b d c)
    (vs : List V) (ok : four f vs = true) :
    ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs, ∀ d ∈ vs, f a b c d = true := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [four,Bool.and_eq_true] at ok
    have h := three_all _ (s2 v) (s3 v) _ ok.1
    intro a ha b hb c hc d hd
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h b hb c hc d hd
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [s1]; exact h a (by simp [ha]) c hc d hd
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [s2,s1]; exact h a (by simp [ha]) b (by simp [hb]) d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [s3,s2,s1]; exact h a (by simp [ha]) b (by simp [hb]) c (by simp [hc])
    exact ih ok.2 a ha b hb c hc d hd

theorem symm_all {R : Type} [CommRing R] (f : Polar R) (check : R → Bool)
    (vs : List (Point R)) (ok : four (fun a b c d => check (symm4 f a b c d)) vs = true) :
    ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs, ∀ d ∈ vs, check (symm4 f a b c d) = true := by
  apply four_all (fun a b c d => check (symm4 f a b c d)) _ _ _ vs ok
  all_goals
    intro a b c d
    apply congrArg check
    unfold symm4 triple pair
    grind

end Cube4Maximum.Subdivision
