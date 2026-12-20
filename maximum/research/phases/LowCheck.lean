import Check
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section

def lowP (x : Point ℝ) (N : ℝ) :=
  let u := 5*(x 0+x 1)+2*(x 2+x 3)
  let T := x 4
  let B := (u+5*T)^2+50*barS x-2*(5*T)^2
  (960*u*(x 0*x 1*x 2*x 3)*T - B*N)*u - 10*(x 2*x 2)*(x 0*x 1*x 2*x 3)*T
end

namespace Low
open Bar

def P (x : Point Poly) (ss : List Ray) :=
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let u := Sparse.add (Sparse.scale 5 (Sparse.add (x 0) (x 1)))
    (Sparse.scale 2 (Sparse.add (x 2) (x 3)))
  let v := Sparse.scale 5 (x 4)
  let w := Sparse.add u v
  let b := sub (Sparse.add (mul w w) (Sparse.scale 50 (S x))) (Sparse.scale 2 (mul v v))
  sub (mul (sub (mul (mul (Sparse.scale 960 u) prod) (x 4)) (mul b (N x ss))) u)
    (mul (mul (Sparse.scale 10 (mul (x 2) (x 2))) prod) (x 4))

def test (x : Point Poly) (ss : List Ray) (outside : Bool) :=
  check (if outside then sub (Sparse.scale 9 (x 4)) (Sparse.add (x 0) (x 1)) else P x ss)

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = lowP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [P,lowP,eval_sub,eval_mul,eval_scale,eval_add,pow_two,s_eval,n_eval]
  unfold atPoint
  push_cast
  rfl

theorem test_sound (ss : List Ray) (outside : Bool)
    (ok : test x ss outside = true) (ht : ∀ i, 0 ≤ t i)
    (hl : 9*atPoint x t 4 < atPoint x t 0 + atPoint x t 1) :
    0 ≤ lowP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  unfold test at ok
  have q := Sparse.sound _ ok t ht
  cases outside
  · simpa only [Bool.false_eq_true,ite_false,p_eval] using q
  · simp only [ite_true,eval_sub,eval_scale,eval_add] at q
    push_cast at q
    exact False.elim (not_le.mpr hl (sub_nonneg.mp q))
end Low

def lowTests (vs ss : List Ray) (outside : Bool) :=
  match vs with
  | [a,b,c,d,e] => Low.test (Bar.rays a b c d e) ss outside
  | _ => false

theorem lowTested (vs ss : List Ray) (outside : Bool)
    (ok : lowTests vs ss outside = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hl : 9*x 4 < x 0+x 1) :
    0 ≤ lowP x (num (ss.map liftI) x x x x) := by
  unfold lowTests at ok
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
    rw [xy] at hl ⊢
    exact Low.test_sound _ y ss outside ok hy hl
  · contradiction

#print axioms lowTested
end Cube4Maximum.Subdivision
