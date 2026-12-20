import LowCheck

namespace Cube4Maximum.Subdivision
open Sparse
set_option maxHeartbeats 1400000

noncomputable def earlyP (x : Point ℝ) (N : ℝ) :=
  let l := x 0+x 1+x 2+x 3
  let S := barS x
  let T := x 4
  let B := 384*l^2*S - 32*l^4 -192*T^2*(l^2+4*S)+384*l*T^3
  (x 0*x 1*x 2*x 3)*T*(100*B-S*(x 0-x 3)^2) - 800*l*S^2*N

namespace Early
open Bar
def P (x : Point Poly) (ss : List Ray) :=
  let l := Sparse.add (Sparse.add (Sparse.add (x 0) (x 1)) (x 2)) (x 3)
  let l2 := mul l l
  let T := x 4
  let T2 := mul T T
  let B := Sparse.add (sub (sub (mul (Sparse.scale 384 l2) (S x))
    (Sparse.scale 32 (mul l2 l2))) (mul (Sparse.scale 192 T2)
    (Sparse.add l2 (Sparse.scale 4 (S x))))) (mul (Sparse.scale 384 l) (mul T2 T))
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let gap := sub (x 0) (x 3)
  sub (mul (mul prod T) (sub (Sparse.scale 100 B) (mul (S x) (mul gap gap))))
    (mul (mul (Sparse.scale 800 l) (mul (S x) (S x))) (N x ss))

def test (x : Point Poly) (ss : List Ray) (flag : Nat) :=
  check (if flag = 0 then Low.P x ss else if flag = 1 then
    sub (Sparse.scale 575 (x 4)) (Sparse.add (Sparse.add (Sparse.add
      (Sparse.scale 100 (x 0)) (Sparse.scale 42 (x 1)))
      (Sparse.scale 32 (x 2))) (Sparse.scale 27 (x 3))) else P x ss)

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = earlyP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [P,earlyP,eval_sub,eval_mul,eval_scale,eval_add,s_eval,n_eval]
  unfold atPoint
  push_cast
  ring

theorem test_sound (ss : List Ray) (flag : Nat)
    (ok : test x ss flag = true) (ht : ∀ i, 0 ≤ t i)
    (hl : 575*atPoint x t 4 < 100*atPoint x t 0+42*atPoint x t 1+
      32*atPoint x t 2+27*atPoint x t 3) :
    0 ≤ lowP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) ∨
    0 ≤ earlyP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  unfold test at ok
  have q := Sparse.sound _ ok t ht
  split at q
  · exact .inl (by rwa [Low.p_eval] at q)
  split at q
  · simp only [eval_sub,eval_scale,eval_add] at q
    push_cast at q
    exact False.elim (not_le.mpr hl (sub_nonneg.mp q))
  · exact .inr (by rwa [p_eval] at q)
end Early

def earlyTests (vs ss : List Ray) (flag : Nat) :=
  match vs with
  | [a,b,c,d,e] => Early.test (Bar.rays a b c d e) ss flag
  | _ => false

theorem earlyTested (vs ss : List Ray) (flag : Nat)
    (ok : earlyTests vs ss flag = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hl : 575*x 4 < 100*x 0+42*x 1+32*x 2+27*x 3) :
    0 ≤ lowP x (num (ss.map liftI) x x x x) ∨ 0 ≤ earlyP x (num (ss.map liftI) x x x x) := by
  unfold earlyTests at ok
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
    exact Early.test_sound _ y ss flag ok hy hl
  · contradiction

#print axioms earlyTested
end Cube4Maximum.Subdivision
