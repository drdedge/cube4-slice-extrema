import Peak

namespace Cube4Maximum.Sparse

abbrev Exp := Nat × Nat × Nat × Nat × Nat
abbrev Poly := List (Exp × Int)

-- The key only guides merging. Equality is always checked on the
-- full exponent vector, so no degree bound or sorting premise is needed.
def key (e : Exp) :=
  e.1 + 16*(e.2.1 + 16*(e.2.2.1 + 16*(e.2.2.2.1 + 16*e.2.2.2.2)))

def merge : Nat → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | n+1, a::p, b::q =>
    if key a.1 < key b.1 then a :: merge n p (b::q)
    else if a.1 == b.1 then
      let z := a.2+b.2
      if z == 0 then merge n p q else (a.1,z) :: merge n p q
    else b :: merge n (a::p) q

def add (p q : Poly) := merge (p.length+q.length) p q
def scale (k : Int) (p : Poly) : Poly := p.map fun a => (a.1,k*a.2)
def sub (p q : Poly) := add p (scale (-1) q)
def plus (e f : Exp) : Exp :=
  (e.1+f.1,e.2.1+f.2.1,e.2.2.1+f.2.2.1,e.2.2.2.1+f.2.2.2.1,e.2.2.2.2+f.2.2.2.2)
def shift (a : Exp × Int) (p : Poly) : Poly :=
  p.map fun b => (plus a.1 b.1,a.2*b.2)
def mul : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => add (shift a q) (mul p q)
def const (k : Int) : Poly := [((0,0,0,0,0),k)]
def linear (a b c d e : Int) : Poly :=
  [((1,0,0,0,0),a),((0,1,0,0,0),b),((0,0,1,0,0),c),
   ((0,0,0,1,0),d),((0,0,0,0,1),e)]
def check (p : Poly) := p.all fun a => decide (0 ≤ a.2)

noncomputable section
def mon (x : Fin 5 → ℝ) (e : Exp) :=
  x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2.1 * x 3 ^ e.2.2.2.1 * x 4 ^ e.2.2.2.2
def eval (x : Fin 5 → ℝ) : Poly → ℝ
  | [] => 0
  | a::p => a.2 * mon x a.1 + eval x p

variable (x : Fin 5 → ℝ)

theorem eval_append (p q : Poly) : eval x (p ++ q) = eval x p + eval x q := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval,ih,add_assoc]

theorem eval_merge (n : Nat) (p q : Poly) : eval x (merge n p q) = eval x p + eval x q := by
  induction n generalizing p q with
  | zero => exact eval_append x p q
  | succ n ih =>
    cases p with
    | nil => simp [merge,eval]
    | cons a p =>
      cases q with
      | nil => simp [merge,eval]
      | cons b q =>
        rw [merge]
        split
        · simp only [eval,ih]; ring
        split
        · rename_i h
          have he := eq_of_beq h
          simp only
          split
          · rename_i hz
            have hh := congrArg (fun z : Int => (z : ℝ)) (eq_of_beq hz)
            simp only [Int.cast_add,Int.cast_zero] at hh
            simp only [ih,eval,he]
            rw [show (a.2:ℝ) = -b.2 by linarith]
            ring
          · simp only [eval,ih,he,Int.cast_add]; ring
        · simp only [eval,ih]; ring

@[simp] theorem eval_add (p q : Poly) : eval x (add p q) = eval x p + eval x q :=
  eval_merge x _ _ _

@[simp] theorem eval_scale (k : Int) (p : Poly) : eval x (scale k p) = k * eval x p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih =>
    unfold scale at *
    simp only [List.map_cons,eval,ih,Int.cast_mul]
    ring

@[simp] theorem eval_sub (p q : Poly) : eval x (sub p q) = eval x p - eval x q := by
  simp [sub,sub_eq_add_neg]

theorem eval_shift (a : Exp × Int) (p : Poly) :
    eval x (shift a p) = a.2 * mon x a.1 * eval x p := by
  induction p with
  | nil => simp [shift,eval]
  | cons b p ih =>
    unfold shift at *
    simp only [List.map_cons,eval,ih,Int.cast_mul]
    simp only [mon,plus,pow_add]
    ring

@[simp] theorem eval_mul (p q : Poly) : eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => rw [mul,eval_add,eval_shift,ih,eval,add_mul]

@[simp] theorem eval_const (k : Int) : eval x (const k) = k := by simp [eval,const,mon]

@[simp] theorem eval_linear (a b c d e : Int) :
    eval x (linear a b c d e) = a*x 0+b*x 1+c*x 2+d*x 3+e*x 4 := by
  simp [linear,eval,mon,add_assoc]

theorem sound (p : Poly) (ok : check p = true) (y : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ y i) :
    0 ≤ eval y p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [check,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [eval]
    refine add_nonneg (mul_nonneg (by exact_mod_cast ok.1) ?_) (ih ok.2)
    unfold mon
    have := hx 0
    have := hx 1
    have := hx 2
    have := hx 3
    have := hx 4
    positivity

#print axioms sound
end
end Cube4Maximum.Sparse
