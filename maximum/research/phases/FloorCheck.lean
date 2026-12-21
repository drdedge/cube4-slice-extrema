import DiagSlabCheck
import FloorBase

set_option maxHeartbeats 3000000
namespace Cube4Maximum.Subdivision
open Sparse


noncomputable section
def floorH (x : Point ℝ) := 10000*(x 4*x 4)-12100*barS x
def floorG (x : Point ℝ) := 25*barS x-9*(x 4*x 4)
def floorP (x : Point ℝ) (N l : ℝ) :=
  16*(x 0*x 1*x 2*x 3)*(100000*floorB l (barS x) (x 4)-1000*1000^4*l*barS x*(x 0-x 3)^2)-
    100000000*1000^4*l*(barS x)^2*N
def floorGoal (x : Point ℝ) (N : ℝ) : Prop :=
  ∃ r : Ray, diagSlabNorm r ≤ 4000000 ∧ x 0 ≤ diagSlabL x r ∧ 0 ≤ floorP x N (diagSlabL x r)
end

namespace FloorCert
open Bar DiagSlab
def upper (x : Point Poly) := sub (Sparse.scale 10000 (mul (x 4) (x 4))) (Sparse.scale 12100 (S x))
def lower (x : Point Poly) := sub (Sparse.scale 25 (S x)) (Sparse.scale 9 (mul (x 4) (x 4)))

def B (l s t : Poly) :=
  let T := mul t t
  let X := Sparse.add (Sparse.scale 4 s) T
  let u := Sparse.scale 4000000 s
  let v := mul l l
  let z := sub u v
  let e := mul (Sparse.scale 1000 l) (Sparse.add (mul X X) (Sparse.scale 16 (mul s T)))
  let f := mul (mul (Sparse.scale 2 t) X) (Sparse.add u v)
  Sparse.add (Sparse.scale 1000000000000 (sub e f))
    (mul (sub (Sparse.scale 1100000 t) (Sparse.scale 254 l)) (mul z z))

def P (x : Point Poly) (ss : List Ray) (r : Ray) :=
  let l := L x r
  let d := sub (x 0) (x 3)
  let p := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  sub (mul (Sparse.scale 16 p)
    (sub (Sparse.scale 100000 (B l (S x) (x 4)))
      (mul (mul (Sparse.scale 1000000000000000 l) (S x)) (mul d d))))
    (mul (mul (Sparse.scale 100000000000000000000 l) (mul (S x) (S x))) (Slab.raw x ss))

def test (x : Point Poly) (ss : List Ray) (k : Int) (m n : Poly) (r : Ray) :=
  decide (diagSlabNorm r ≤ 4000000) && check (sub (L x r) (x 0)) && decide (0 ≤ k) && check m && check n &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss r))
      (Sparse.add (mul (upper x) m) (mul (lower x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem upper_eval : eval t (upper x) = floorH (atPoint x t) := by simp [upper,floorH,atPoint]
@[simp] theorem lower_eval : eval t (lower x) = floorG (atPoint x t) := by simp [lower,floorG,atPoint]
@[simp] theorem b_eval (l s u : Poly) :
    eval t (B l s u) = floorB (eval t l) (eval t s) (eval t u) := by
  simp only [B,floorB,eval_sub,eval_mul,eval_scale,eval_add]
  push_cast
  ring

@[simp] theorem p_eval (ss : List Ray) (r : Ray) :
    eval t (P x ss r) = floorP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) (diagSlabL (atPoint x t) r) := by
  simp only [P,floorP,b_eval,eval_sub,eval_mul,eval_scale,l_eval,s_eval,Slab.raw_eval]
  unfold atPoint
  push_cast
  ring

theorem test_sound (ss : List Ray) (k : Int) (m n : Poly) (r : Ray)
    (ok : test x ss k m n r = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ floorH (atPoint x t)) (hg : 0 ≤ floorG (atPoint x t)) :
    floorGoal (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hc,hl⟩,hk⟩,hm⟩,hn⟩,hp⟩ := ok
  refine ⟨r,hc,?_,?_⟩
  · simpa only [eval_sub,l_eval,sub_nonneg,atPoint] using Sparse.sound _ hl t ht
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
end FloorCert

def floorTests (vs ss : List Ray) (k : Int) (m n : Poly) (r : Ray) :=
  match vs with
  | [a,b,c,d,e] => FloorCert.test (Bar.rays a b c d e) ss k m n r
  | _ => false

theorem floorTested (vs ss : List Ray) (k : Int) (m n : Poly) (r : Ray)
    (ok : floorTests vs ss k m n r = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ floorH x) (hg : 0 ≤ floorG x) :
    floorGoal x (slabRaw (ss.map liftI) x) := by
  unfold floorTests at ok
  split at ok
  · rename_i a b c d e
    simp only [List.map_cons,List.map_nil,InCone] at hx
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r',hr,_,⟨s,hs,_,⟨t,ht,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := hx
    let y : Point ℝ := ![p,q,r',s,t]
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
    exact FloorCert.test_sound _ y ss k m n r ok hy hne hh hg
  · contradiction

#print axioms floorTested
end Cube4Maximum.Subdivision
