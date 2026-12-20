import Poly
import Integer
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section
def barS (x : Point ℝ) := x 0*x 0 + x 1*x 1 + x 2*x 2 + x 3*x 3
def barH (x : Point ℝ) := barS x - 13*(x 4*x 4)
def barG (x : Point ℝ) := 3367*barS x - 25000*barH x
def barK (x : Point ℝ) := 13*barS x - 6*barH x
def barB (x : Point ℝ) := barK x*(416*barS x - 169*barH x) - 864*(barH x*barH x)
def barP (x : Point ℝ) (N : ℝ) := barB x*(x 0*x 1*x 2*x 3)-26*(barK x*barS x)*N
end

namespace Bar
def rays (a b c d e : Ray) : Point Poly :=
  fun i => linear (a i) (b i) (c i) (d i) (e i)

def S (x : Point Poly) :=
  Sparse.add (Sparse.add (Sparse.add (mul (x 0) (x 0)) (mul (x 1) (x 1)))
    (mul (x 2) (x 2))) (mul (x 3) (x 3))
def H (x : Point Poly) := sub (S x) (Sparse.scale 13 (mul (x 4) (x 4)))
def G (x : Point Poly) := sub (Sparse.scale 3367 (S x)) (Sparse.scale 25000 (H x))
def K (x : Point Poly) := sub (Sparse.scale 13 (S x)) (Sparse.scale 6 (H x))
def B (x : Point Poly) :=
  sub (mul (K x) (sub (Sparse.scale 416 (S x)) (Sparse.scale 169 (H x))))
    (Sparse.scale 864 (mul (H x) (H x)))
def N (x : Point Poly) : List Ray → Poly
  | [] => []
  | s::ss =>
    let w := sub (Sparse.add (Sparse.add (Sparse.add (Sparse.scale (s 0) (x 0))
      (Sparse.scale (s 1) (x 1))) (Sparse.scale (s 2) (x 2))) (Sparse.scale (s 3) (x 3))) (x 4)
    Sparse.add (Sparse.scale (s 0*s 1*s 2*s 3) (mul (mul (x 4) w) (mul w w))) (N x ss)
def P (x : Point Poly) (ss : List Ray) :=
  sub (mul (B x) (mul (mul (x 0) (x 1)) (mul (x 2) (x 3))))
    (mul (Sparse.scale 26 (mul (K x) (S x))) (N x ss))
def sq := mul (linear 1 1 1 1 1) (linear 1 1 1 1 1)
def test (x : Point Poly) (ss : List Ray) (k : Int) (m n : Poly) :=
  decide (0 ≤ k) && check m && check n &&
    check (sub (if k == 0 then Sparse.scale (-1) sq else Sparse.scale k (P x ss))
      (Sparse.add (mul (H x) m) (mul (G x) n)))

noncomputable def atPoint (x : Point Poly) (t : Point ℝ) : Point ℝ := fun i => eval t (x i)
variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem s_eval : eval t (S x) = barS (atPoint x t) := by simp [S,barS,atPoint]
@[simp] theorem h_eval : eval t (H x) = barH (atPoint x t) := by simp [H,barH,atPoint]
@[simp] theorem g_eval : eval t (G x) = barG (atPoint x t) := by simp [G,barG]
@[simp] theorem k_eval : eval t (K x) = barK (atPoint x t) := by simp [K,barK]
@[simp] theorem b_eval : eval t (B x) = barB (atPoint x t) := by simp [B,barB]
@[simp] theorem n_eval (ss : List Ray) :
    eval t (N x ss) = num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [N, List.map_cons,num,term,wall,eval_add,eval_sub,eval_scale,eval_mul,ih]
    unfold liftI atPoint
    push_cast
    ring
@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = barP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [P,barP,eval_sub,eval_mul,eval_scale,b_eval,k_eval,s_eval,n_eval]
  unfold atPoint
  push_cast
  ring

theorem test_sound (ss : List Ray) (k : Int) (m n : Poly)
    (ok : test x ss k m n = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ barH (atPoint x t)) (hg : 0 ≤ barG (atPoint x t)) :
    0 ≤ barP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hk,hm⟩,hn⟩,hp⟩ := ok
  have pos := add_nonneg (mul_nonneg hh (Sparse.sound m hm t ht))
    (mul_nonneg hg (Sparse.sound n hn t ht))
  have h := Sparse.sound _ hp t ht
  rw [eval_sub,eval_add,eval_mul,eval_mul,h_eval,g_eval] at h
  have q := pos.trans (sub_nonneg.mp h)
  by_cases hz : k = 0
  · simp [hz,sq] at q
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
end Bar

def barrierTests (vs ss : List Ray) (k : Int) (m n : Poly) :=
  match vs with
  | [a,b,c,d,e] => Bar.test (Bar.rays a b c d e) ss k m n
  | _ => false

theorem barrierTested (vs ss : List Ray) (k : Int) (m n : Poly)
    (ok : barrierTests vs ss k m n = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ barH x) (hg : 0 ≤ barG x) :
    0 ≤ barP x (num (ss.map liftI) x x x x) := by
  unfold barrierTests at ok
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
    exact Bar.test_sound _ y ss k m n ok hy hne hh hg
  · contradiction

#print axioms barrierTested
end Cube4Maximum.Subdivision
