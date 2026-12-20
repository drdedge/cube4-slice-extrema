import Check
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section

def strictDist (x : Point ℝ) (a b c d : ℝ) :=
  (x 0 - a*x 4)^2 + (x 1 - b*x 4)^2 + (x 2 - c*x 4)^2 + (x 3 - d*x 4)^2

def strictP (x : Point ℝ) (N : ℝ) :=
  10000*((16*(x 0*x 1*x 2*x 3)-N)*(barS x*barS x)) -
    (x 0*x 1*x 2*x 3)*(strictDist x 2 2 2 1 * strictDist x 3 2 0 0)
end

namespace Strict
open Bar
def diffSq (x : Point Poly) (i : Fin 5) (a : Int) :=
  let y := sub (x i) (Sparse.scale a (x 4))
  mul y y

def dist (x : Point Poly) (a b c d : Int) :=
  Sparse.add (Sparse.add (Sparse.add (diffSq x 0 a) (diffSq x 1 b))
    (diffSq x 2 c)) (diffSq x 3 d)

def P (x : Point Poly) (ss : List Ray) :=
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  sub (Sparse.scale 10000 (mul (sub (Sparse.scale 16 prod) (N x ss)) (mul (S x) (S x))))
    (mul prod (mul (dist x 2 2 2 1) (dist x 3 2 0 0)))

def test (x : Point Poly) (ss : List Ray) (k : Int) (m n : Poly) :=
  decide (0 ≤ k) &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss))
      (mul (Bar.H x) (sub m n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem dist_eval (a b c d : Int) :
    eval t (dist x a b c d) = strictDist (atPoint x t) a b c d := by
  simp [dist,diffSq,strictDist,atPoint,pow_two]

@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = strictP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [P,strictP,eval_sub,eval_mul,eval_scale,dist_eval,s_eval,n_eval]
  unfold atPoint
  push_cast
  rfl

theorem test_sound (ss : List Ray) (k : Int) (m n : Poly)
    (ok : test x ss k m n = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : barH (atPoint x t) = 0) :
    0 ≤ strictP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hk,hp⟩ := ok
  have q := Sparse.sound _ hp t ht
  rw [eval_sub,eval_mul,h_eval,hh,zero_mul,sub_zero] at q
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
end Strict

def strictTests (vs ss : List Ray) (k : Int) (m n : Poly) :=
  match vs with
  | [a,b,c,d,e] => Strict.test (Bar.rays a b c d e) ss k m n
  | _ => false

theorem strictTested (vs ss : List Ray) (k : Int) (m n : Poly)
    (ok : strictTests vs ss k m n = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : barH x = 0) :
    0 ≤ strictP x (num (ss.map liftI) x x x x) := by
  unfold strictTests at ok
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
    rw [xy] at hh ⊢
    exact Strict.test_sound _ y ss k m n ok hy hne hh
  · contradiction

#print axioms strictTested
end Cube4Maximum.Subdivision
