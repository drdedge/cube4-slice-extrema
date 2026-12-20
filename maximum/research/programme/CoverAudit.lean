import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A bounded certificate search. The point type need not be computable.
Only cells, encoded witnesses and the one-cell rule occur in the evaluator. -/
namespace CoverAudit
variable {X C W : Type}

inductive Step (C W : Type) where
  | close
  | refute (w : W)
  | split (left right : C)

abbrev Report (C W : Type) := Sum W (List C)

/-- A counterexample takes priority. Otherwise retain every open cell. -/
def merge : Report C W → Report C W → Report C W
  | .inl w, _ => .inl w
  | .inr _, .inl w => .inl w
  | .inr l, .inr r => .inr (l ++ r)

def run (rule : C → Step C W) : ℕ → C → Report C W
  | n, c => match rule c with
    | .close => .inr []
    | .refute w => .inl w
    | .split l r => match n with
      | 0 => .inr [c]
      | n+1 => merge (run rule n l) (run rule n r)

/-- A decreasing rank supplies a sufficient stopping depth. This theorem
concerns termination with no unresolved cells, independently of soundness. -/
theorem complete (rule : C → Step C W) (rank : C → ℕ)
    (drops : ∀ c l r, rule c = .split l r → rank l < rank c ∧ rank r < rank c)
    (n : ℕ) (c : C) (enough : rank c ≤ n) :
    run rule n c = .inr [] ∨ ∃ w, run rule n c = .inl w := by
  induction n generalizing c with
  | zero =>
    rw [run]
    cases e : rule c with
    | close => exact .inl rfl
    | refute w => exact .inr ⟨w,rfl⟩
    | split l r => have := (drops c l r e).1; omega
  | succ n ih =>
    rw [run]
    cases e : rule c with
    | close => exact .inl rfl
    | refute w => exact .inr ⟨w,rfl⟩
    | split l r =>
      obtain ⟨hl,hr⟩ := drops c l r e
      simp only
      rcases ih l (by omega) with el|⟨w,el⟩
      · rw [el]
        rcases ih r (by omega) with er|⟨w,er⟩
        · rw [er]; exact .inl rfl
        · rw [er]; exact .inr ⟨w,rfl⟩
      · rw [el]; exact .inr ⟨w,rfl⟩

structure Problem (X C W : Type) where
  inside : C → X → Prop
  good : X → Prop
  decode : W → X

namespace Problem
variable (p : Problem X C W)

/-- Children may overlap. A witness must violate the original claim,
even if the split overestimates the feasible domain. -/
def valid (c : C) : Step C W → Prop
  | .close => ∀ x, p.inside c x → p.good x
  | .refute w => ¬ p.good (p.decode w)
  | .split l r => ∀ x, p.inside c x → p.inside l x ∨ p.inside r x

def sound (c : C) : Report C W → Prop
  | .inl w => ¬ p.good (p.decode w)
  | .inr cells => ∀ x, p.inside c x → ¬ p.good x → ∃ d ∈ cells, p.inside d x

theorem run_sound (rule : C → Step C W) (ok : ∀ c, p.valid c (rule c))
    (n : ℕ) (c : C) : p.sound c (run rule n c) := by
  induction n generalizing c with
  | zero =>
    have h := ok c
    rw [run]
    cases e : rule c <;> rw [e] at h <;> simp only [valid] at h
    · exact fun x hx bad => (bad (h x hx)).elim
    · exact h
    · exact fun x hx _ => ⟨c, by simp, hx⟩
  | succ n ih =>
    have h := ok c
    rw [run]
    cases e : rule c <;> rw [e] at h <;> simp only [valid] at h
    · exact fun x hx bad => (bad (h x hx)).elim
    · exact h
    · rename_i l r
      change p.sound c (merge (run rule n l) (run rule n r))
      have hl := ih l
      have hr := ih r
      cases el : run rule n l <;> rw [el] at hl
      · exact hl
      cases er : run rule n r <;> rw [er] at hr
      · exact hr
      intro x hx bad
      rcases h x hx with hx | hx
      · obtain ⟨d,hd,hin⟩ := hl x hx bad
        exact ⟨d,List.mem_append_left _ hd,hin⟩
      · obtain ⟨d,hd,hin⟩ := hr x hx bad
        exact ⟨d,List.mem_append_right _ hd,hin⟩

theorem certified (rule : C → Step C W) (ok : ∀ c, p.valid c (rule c))
    {n : ℕ} {c : C} (done : run rule n c = .inr []) :
    ∀ x, p.inside c x → p.good x := by
  have h := p.run_sound rule ok n c
  rw [done] at h
  intro x hx
  by_contra bad
  obtain ⟨d,hd,_⟩ := h x hx bad
  simp at hd

end Problem
namespace Triangle

/-- Maximise x y on the simplex x,y ≥ 0, x+y ≤ 4. Split along the
first coordinate only. Witnesses encode a point of the sloping edge. -/
def problem (k : ℕ) : Problem (ℝ × ℝ) (ℕ × ℕ) ℕ where
  inside c p := c.1 ≤ p.1 ∧ p.1 ≤ c.2
  good p := 0 ≤ p.1 → 0 ≤ p.2 → p.1+p.2 ≤ 4 → p.1*p.2 ≤ k
  decode i := (i,4-(i:ℝ))

def rule (k : ℕ) (c : ℕ × ℕ) : Step (ℕ × ℕ) ℕ :=
  let m := (c.1+c.2)/2
  if c.2 ≤ 2 ∧ c.2*(4-c.2) ≤ k then .close
  else if 2 ≤ c.1 ∧ c.1 ≤ 4 ∧ c.1*(4-c.1) ≤ k then .close
  else if m ≤ 4 ∧ k < m*(4-m) then .refute m
  else .split (c.1,m) (m,c.2)

private theorem correct (k : ℕ) (c : ℕ × ℕ) : (problem k).valid c (rule k c) := by
  have cast (i : ℕ) (hi : i ≤ 4) :
      ((i*(4-i) : ℕ) : ℝ) = i*(4-(i:ℝ)) := by rw [Nat.cast_mul, Nat.cast_sub hi]; simp
  unfold rule
  dsimp only
  split
  · next h =>
      have hu : (c.2 : ℝ) ≤ 2 := by exact_mod_cast h.1
      have hk := Nat.cast_le (α := ℝ) |>.mpr h.2
      rw [cast _ (by omega)] at hk
      rintro ⟨x,y⟩ ⟨_,hx⟩ xp _ xy
      dsimp only at *
      nlinarith [mul_nonneg xp (show 0 ≤ 4-x-y by linarith),
        mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 4-c.2-x by linarith)]
  split
  · next h =>
      have hl : 2 ≤ (c.1 : ℝ) := by exact_mod_cast h.1
      have hk := Nat.cast_le (α := ℝ) |>.mpr h.2.2
      rw [cast _ h.2.1] at hk
      rintro ⟨x,y⟩ ⟨hx,_⟩ xp _ xy
      dsimp only at *
      nlinarith [mul_nonneg xp (show 0 ≤ 4-x-y by linarith),
        mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+c.1-4 by linarith)]
  split
  · next h =>
      have hk := Nat.cast_lt (α := ℝ) |>.mpr h.2
      rw [cast _ h.1] at hk
      have hm : (((c.1+c.2)/2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h.1
      exact fun bad => hk.not_ge (bad (Nat.cast_nonneg _) (sub_nonneg.mpr hm) (by simp [problem]))
  intro x hx
  exact (le_total x.1 (((c.1+c.2)/2 : ℕ) : ℝ)).imp
    (fun h => ⟨hx.1,h⟩) (fun h => ⟨h,hx.2⟩)

example : run (rule 4) 0 (0,4) = .inr [(0,4)] := by decide +kernel
theorem counterexample : ¬ (problem 3).good ((problem 3).decode 2) := by
  have h := (problem 3).run_sound (rule 3) (correct 3) 1 (0,4)
  rw [show run (rule 3) 1 (0,4) = .inl 2 by decide +kernel] at h
  exact h

theorem maximum (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 4) :
    x*y ≤ 4 := by
  have h := (problem 4).certified (rule 4) (correct 4) (n := 1) (c := (0,4))
    (by decide +kernel) (x,y) (by simp [problem,hx]; linarith)
  simpa using h hx hy hs

theorem optimum : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 4 ∧ a*b = 4 ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 4 → x*y ≤ a*b := by
  exact ⟨2,2,by norm_num,by norm_num,by norm_num,by norm_num,
    by rw [show (2:ℝ)*2 = 4 by norm_num]; exact maximum⟩

end Triangle
#print axioms Problem.run_sound
#print axioms complete
#print axioms Triangle.maximum
#print axioms Triangle.optimum
end CoverAudit
