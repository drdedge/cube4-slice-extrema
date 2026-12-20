import SlabCheck
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section

def widerP (x : Point ℝ) (N : ℝ) :=
  let p := x 0*x 1*x 2*x 3
  192*(p*(1104*barS x+39840*(x 4*x 4))) - 10000*(barS x*(192*p-N))
end

namespace Wider
open Bar

def P (x : Point Poly) (ss : List Ray) :=
  let p := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let v := Sparse.add (Sparse.scale 1104 (S x)) (Sparse.scale 39840 (mul (x 4) (x 4)))
  sub (Sparse.scale 192 (mul p v))
    (Sparse.scale 10000 (mul (S x) (sub (Sparse.scale 192 p) (Slab.raw x ss))))

def test (x : Point Poly) (ss : List Ray) (outside : Bool) :=
  check (if outside then sub (Sparse.add (x 0) (x 1)) (Sparse.scale 7 (x 4)) else P x ss)

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = widerP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [P,widerP,eval_sub,eval_mul,eval_scale,eval_add,s_eval,Slab.raw_eval]
  unfold atPoint
  push_cast
  rfl

theorem test_sound (ss : List Ray) (outside : Bool)
    (ok : test x ss outside = true) (ht : ∀ i, 0 ≤ t i)
    (hl : atPoint x t 0 + atPoint x t 1 < 7*atPoint x t 4) :
    0 ≤ widerP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  unfold test at ok
  have q := Sparse.sound _ ok t ht
  cases outside
  · simpa only [Bool.false_eq_true,ite_false,p_eval] using q
  · simp only [ite_true,eval_sub,eval_scale,eval_add] at q
    push_cast at q
    exact False.elim (not_le.mpr hl (sub_nonneg.mp q))
end Wider

def widerTests (vs ss : List Ray) (outside : Bool) :=
  match vs with
  | [a,b,c,d,e] => Wider.test (Bar.rays a b c d e) ss outside
  | _ => false

theorem widerTested (vs ss : List Ray) (outside : Bool)
    (ok : widerTests vs ss outside = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hl : x 0+x 1 < 7*x 4) :
    0 ≤ widerP x (slabRaw (ss.map liftI) x) := by
  unfold widerTests at ok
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
    exact Wider.test_sound _ y ss outside ok hy hl
  · contradiction

#print axioms widerTested
end Cube4Maximum.Subdivision
