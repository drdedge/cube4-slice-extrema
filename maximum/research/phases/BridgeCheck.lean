import Check

set_option maxHeartbeats 1800000
namespace Cube4Maximum.Subdivision
open Sparse

def bridgeWeight (mode : ℕ) : ℤ := if mode = 0 then 1 else if mode = 1 then 10 else 5

noncomputable section
def bridgeH (x : Point ℝ) := 529*(x 4*x 4)-16*barS x
def bridgeG (x : Point ℝ) := 16641*barS x-250000*(x 4*x 4)
def bridgeJ (mode : ℕ) : ℝ := bridgeWeight mode
def bridgeL (x : Point ℝ) (mode : ℕ) :=
  if mode = 0 then x 0+x 1+x 2+x 3 else if mode = 1 then 11*(x 0+x 1+x 2)+6*x 3 else 7*(x 0+x 1)

def bridgeP (x : Point ℝ) (N : ℝ) (mode K : ℕ) :=
  let l := bridgeL x mode
  let j := bridgeJ mode
  let T := x 4
  let S := barS x
  let B := 384*l^2*S*j^2 - 32*l^4 - 192*T^2*(l^2+4*S*j^2)*j^2 +
    384*l*T^3*j^3 + K*(4*S*j^2-l^2)^2
  (x 0*x 1*x 2*x 3)*T*(10000*B-S*(x 0-x 3)^2*j^4) - 80000*l*S^2*N*j^3

def bridgeGoal (x : Point ℝ) (N : ℝ) : Prop :=
  ∃ mode K : ℕ, (K = 16 ∨ (K = 21 ∧ 49*(bridgeJ mode)^2*barS x ≤ 25*(bridgeL x mode)^2)) ∧
    0 ≤ bridgeP x N mode K
end

namespace Bridge
open Bar
def upper (x : Point Poly) := sub (Sparse.scale 529 (mul (x 4) (x 4))) (Sparse.scale 16 (S x))
def lower (x : Point Poly) := sub (Sparse.scale 16641 (S x)) (Sparse.scale 250000 (mul (x 4) (x 4)))
def L (x : Point Poly) (mode : ℕ) :=
  if mode = 0 then Sparse.add (Sparse.add (Sparse.add (x 0) (x 1)) (x 2)) (x 3)
  else if mode = 1 then
    Sparse.add (Sparse.scale 11 (Sparse.add (Sparse.add (x 0) (x 1)) (x 2))) (Sparse.scale 6 (x 3))
  else Sparse.scale 7 (Sparse.add (x 0) (x 1))

def condition (x : Point Poly) (mode : ℕ) :=
  sub (Sparse.scale 25 (mul (L x mode) (L x mode)))
    (Sparse.scale (49*bridgeWeight mode^2) (S x))

def P (x : Point Poly) (ss : List Ray) (mode K : ℕ) :=
  let l := L x mode
  let l2 := mul l l
  let j := bridgeWeight mode
  let T := x 4
  let T2 := mul T T
  let u := Sparse.scale (4*j^2) (S x)
  let e := sub u l2
  let d := sub (x 0) (x 3)
  let B := Sparse.add (Sparse.add (sub (sub (Sparse.scale (384*j^2) (mul l2 (S x)))
    (Sparse.scale 32 (mul l2 l2))) (Sparse.scale (192*j^2) (mul T2 (Sparse.add l2 u))))
    (Sparse.scale (384*j^3) (mul l (mul T T2)))) (Sparse.scale K (mul e e))
  let F := sub (Sparse.scale 10000 B) (Sparse.scale (j^4) (mul (S x) (mul d d)))
  sub (mul (x 0) (mul (x 1) (mul (x 2) (mul (x 3) (mul T F)))))
    (Sparse.scale (80000*j^3) (mul l (mul (S x) (mul (S x) (N x ss)))))

def test (x : Point Poly) (ss : List Ray) (k : Int) (m n : Poly) (mode K : ℕ) :=
  (decide (K = 16) || (decide (K = 21) && check (condition x mode))) && decide (0 ≤ k) && check m && check n &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss mode K))
      (Sparse.add (mul (upper x) m) (mul (lower x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem upper_eval : eval t (upper x) = bridgeH (atPoint x t) := by simp [upper,bridgeH,atPoint]
@[simp] theorem lower_eval : eval t (lower x) = bridgeG (atPoint x t) := by simp [lower,bridgeG,atPoint]
@[simp] theorem l_eval (mode : ℕ) : eval t (L x mode) = bridgeL (atPoint x t) mode := by
  unfold L bridgeL
  split
  · simp [atPoint]
  · split <;> simp [atPoint]

@[simp] theorem p_eval (ss : List Ray) (mode K : ℕ) :
    eval t (P x ss mode K) = bridgeP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) mode K := by
  simp only [P,bridgeP,eval_sub,eval_mul,eval_scale,eval_add,l_eval,s_eval,n_eval,bridgeJ]
  unfold atPoint
  push_cast
  ring

theorem test_sound (ss : List Ray) (k : Int) (m n : Poly) (mode K : ℕ)
    (ok : test x ss k m n mode K = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ bridgeH (atPoint x t)) (hg : 0 ≤ bridgeG (atPoint x t)) :
    bridgeGoal (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hc,hk⟩,hm⟩,hn⟩,hp⟩ := ok
  refine ⟨mode,K,?_,?_⟩
  · rw [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with h|⟨h,cert⟩
    · exact .inl h
    refine .inr ⟨h,?_⟩
    have q := Sparse.sound _ cert t ht
    simp only [condition,eval_sub,eval_scale,eval_mul,l_eval,s_eval] at q
    push_cast at q
    simpa only [bridgeJ,pow_two] using sub_nonneg.mp q
  have pos := add_nonneg (mul_nonneg hh (Sparse.sound m hm t ht))
    (mul_nonneg hg (Sparse.sound n hn t ht))
  have h := Sparse.sound _ hp t ht
  rw [eval_sub,eval_add,eval_mul,eval_mul,upper_eval,lower_eval] at h
  have q := pos.trans (sub_nonneg.mp h)
  by_cases hz : k = 0
  · simp [hz,Bar.sq] at q
    have h0 := ht 0
    have h1 := ht 1
    have h2 := ht 2
    have h3 := ht 3
    have h4 := ht 4
    have ts : t 0+t 1+t 2+t 3+t 4 = 0 := by nlinarith
    exfalso
    apply hne
    have te : t = zero := by
      funext i
      fin_cases i <;> change _ = (0:ℝ) <;> norm_num <;> linarith
    exact te
  · simp only [beq_iff_eq,hz,ite_false,eval_scale,p_eval] at q
    exact nonneg_of_mul_nonneg_right q (by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hz))
end Bridge

def bridgeTests (vs ss : List Ray) (k : Int) (m n : Poly) (mode K : ℕ) :=
  match vs with
  | [a,b,c,d,e] => Bridge.test (Bar.rays a b c d e) ss k m n mode K
  | _ => false

theorem bridgeTested (vs ss : List Ray) (k : Int) (m n : Poly) (mode K : ℕ)
    (ok : bridgeTests vs ss k m n mode K = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ bridgeH x) (hg : 0 ≤ bridgeG x) :
    bridgeGoal x (num (ss.map liftI) x x x x) := by
  unfold bridgeTests at ok
  split at ok
  · rename_i a b c d e
    simp only [List.map_cons,List.map_nil,InCone] at hx
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs,_,⟨t,ht,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := hx
    let y : Point ℝ := ![p,q,r,s,t]
    have hy : ∀ i, 0 ≤ y i := by
      intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hr
      · exact hs
      · exact ht
    have xy : x = Bar.atPoint (Bar.rays a b c d e) y := by
      rw [ex]
      funext i
      simp only [Bar.atPoint,Bar.rays,eval_linear,add,scale,zero,liftI]
      simp [y]
      ring
    have hne : y ≠ zero := by
      intro hz
      apply hn
      rw [xy,hz]
      funext i
      simp [Bar.atPoint,Bar.rays,zero]
    rw [xy] at hh hg ⊢
    exact Bridge.test_sound _ y ss k m n mode K ok hy hne hh hg
  · contradiction

#print axioms bridgeTested
end Cube4Maximum.Subdivision
