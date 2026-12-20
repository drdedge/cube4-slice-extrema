import SlabRaw
import Check
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section

def slabP (x : Point ℝ) (N : ℝ) :=
  let s := x 0+x 1
  let p := x 0*x 1*x 2*x 3
  let t := x 4
  p*t*(192*(20*(s*s)-17*(s*t)+28*barS x) - x 2*x 2) - 34*(s*barS x)*(192*p-N)
end

namespace Slab
open Bar

def raw (x : Point Poly) : List Ray → Poly
  | [] => []
  | s::ss =>
    let w := sub (Sparse.add (Sparse.add (Sparse.add (Sparse.scale (s 0) (x 0))
      (Sparse.scale (s 1) (x 1))) (Sparse.scale (s 2) (x 2))) (Sparse.scale (s 3) (x 3))) (x 4)
    Sparse.add (Sparse.scale (s 0*s 1*s 2*s 3) (mul (mul w w) (mul w w))) (raw x ss)

def P (x : Point Poly) (ss : List Ray) :=
  let p := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let s := Sparse.add (x 0) (x 1)
  let v := Sparse.add (sub (Sparse.scale 20 (mul s s)) (Sparse.scale 17 (mul s (x 4))))
    (Sparse.scale 28 (S x))
  sub (mul (mul p (x 4)) (sub (Sparse.scale 192 v) (mul (x 2) (x 2))))
    (mul (Sparse.scale 34 (mul s (S x))) (sub (Sparse.scale 192 p) (raw x ss)))

def test (x : Point Poly) (ss : List Ray) (outside : Bool) :=
  check (if outside then sub (Sparse.scale 7 (x 4)) (Sparse.add (x 0) (x 1)) else P x ss)

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem raw_eval (ss : List Ray) :
    eval t (raw x ss) = slabRaw (ss.map liftI) (atPoint x t) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [raw, List.map_cons,slabRaw,wall,eval_add,eval_sub,eval_scale,eval_mul,ih]
    unfold liftI atPoint
    push_cast
    ring

@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = slabP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [P,slabP,eval_sub,eval_mul,eval_scale,eval_add,s_eval,raw_eval]
  unfold atPoint
  push_cast
  rfl

theorem test_sound (ss : List Ray) (outside : Bool)
    (ok : test x ss outside = true) (ht : ∀ i, 0 ≤ t i)
    (hl : 7*atPoint x t 4 < atPoint x t 0 + atPoint x t 1) :
    0 ≤ slabP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  unfold test at ok
  have q := Sparse.sound _ ok t ht
  cases outside
  · simpa only [Bool.false_eq_true,ite_false,p_eval] using q
  · simp only [ite_true,eval_sub,eval_scale,eval_add] at q
    push_cast at q
    exact False.elim (not_le.mpr hl (sub_nonneg.mp q))
end Slab

def slabTests (vs ss : List Ray) (outside : Bool) :=
  match vs with
  | [a,b,c,d,e] => Slab.test (Bar.rays a b c d e) ss outside
  | _ => false

theorem slabTested (vs ss : List Ray) (outside : Bool)
    (ok : slabTests vs ss outside = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hl : 7*x 4 < x 0+x 1) :
    0 ≤ slabP x (slabRaw (ss.map liftI) x) := by
  unfold slabTests at ok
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
    exact Slab.test_sound _ y ss outside ok hy hl
  · contradiction

#print axioms slabTested
end Cube4Maximum.Subdivision
