import SlabCheck

set_option maxHeartbeats 1800000
namespace Cube4Maximum.Subdivision
open Sparse


def diagSlabNorm (r : Ray) := r 0^2+r 1^2+r 2^2+r 3^2

noncomputable section
def diagSlabH (x : Point ℝ) := 10000*(x 4*x 4)-529*barS x
def diagSlabG (x : Point ℝ) := 2916*barS x-10000*(x 4*x 4)
def diagSlabL (x : Point ℝ) (r : Ray) :=
  (r 0:ℝ)*x 0+(r 1:ℝ)*x 1+(r 2:ℝ)*x 2+(r 3:ℝ)*x 3

def diagSlabP (x : Point ℝ) (N : ℝ) (r : Ray) :=
  let l := diagSlabL x r
  let t := x 4
  let S := barS x
  let p := x 0*x 1*x 2*x 3
  let B := 1000000*(t*l*(8*S-4*t^2)+300*t^4) +
    (40000*S-l^2)*(3425*S+19886*t^2) - 10000*(S*(x 0-x 3)^2)
  16*(p*B) - 100000000*(S^2*(192*p-N))

def diagSlabGoal (x : Point ℝ) (N : ℝ) : Prop :=
  ∃ r : Ray, diagSlabNorm r ≤ 40000 ∧ 0 ≤ diagSlabL x r ∧ 0 ≤ diagSlabP x N r
end

namespace DiagSlab
open Bar
def upper (x : Point Poly) := sub (Sparse.scale 10000 (mul (x 4) (x 4))) (Sparse.scale 529 (S x))
def lower (x : Point Poly) := sub (Sparse.scale 2916 (S x)) (Sparse.scale 10000 (mul (x 4) (x 4)))
def L (x : Point Poly) (r : Ray) :=
  Sparse.add (Sparse.add (Sparse.add (Sparse.scale (r 0) (x 0)) (Sparse.scale (r 1) (x 1)))
    (Sparse.scale (r 2) (x 2))) (Sparse.scale (r 3) (x 3))

def P (x : Point Poly) (ss : List Ray) (r : Ray) :=
  let l := L x r
  let T := x 4
  let T2 := mul T T
  let e := sub (Sparse.scale 40000 (S x)) (mul l l)
  let d := sub (x 0) (x 3)
  let p := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let R := Sparse.add (mul (mul T l) (sub (Sparse.scale 8 (S x)) (Sparse.scale 4 T2)))
    (Sparse.scale 300 (mul T2 T2))
  let B := sub (Sparse.add (Sparse.scale 1000000 R)
    (mul e (Sparse.add (Sparse.scale 3425 (S x)) (Sparse.scale 19886 T2))))
    (Sparse.scale 10000 (mul (S x) (mul d d)))
  sub (Sparse.scale 16 (mul p B))
    (Sparse.scale 100000000 (mul (mul (S x) (S x)) (sub (Sparse.scale 192 p) (Slab.raw x ss))))

def test (x : Point Poly) (ss : List Ray) (k : Int) (m n : Poly) (r : Ray) :=
  decide (diagSlabNorm r ≤ 40000) && check (L x r) && decide (0 ≤ k) && check m && check n &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss r))
      (Sparse.add (mul (upper x) m) (mul (lower x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem upper_eval : eval t (upper x) = diagSlabH (atPoint x t) := by simp [upper,diagSlabH,atPoint]
@[simp] theorem lower_eval : eval t (lower x) = diagSlabG (atPoint x t) := by simp [lower,diagSlabG,atPoint]
@[simp] theorem l_eval (r : Ray) : eval t (L x r) = diagSlabL (atPoint x t) r := by
  simp [L,diagSlabL,atPoint]

@[simp] theorem p_eval (ss : List Ray) (r : Ray) :
    eval t (P x ss r) = diagSlabP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) r := by
  simp only [P,diagSlabP,eval_sub,eval_mul,eval_scale,eval_add,l_eval,s_eval,Slab.raw_eval]
  unfold atPoint
  push_cast
  ring

theorem test_sound (ss : List Ray) (k : Int) (m n : Poly) (r : Ray)
    (ok : test x ss k m n r = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ diagSlabH (atPoint x t)) (hg : 0 ≤ diagSlabG (atPoint x t)) :
    diagSlabGoal (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hc,hl⟩,hk⟩,hm⟩,hn⟩,hp⟩ := ok
  refine ⟨r,hc,?_,?_⟩
  · simpa only [l_eval] using Sparse.sound _ hl t ht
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
end DiagSlab

def diagSlabTests (vs ss : List Ray) (k : Int) (m n : Poly) (r : Ray) :=
  match vs with
  | [a,b,c,d,e] => DiagSlab.test (Bar.rays a b c d e) ss k m n r
  | _ => false

theorem diagSlabTested (vs ss : List Ray) (k : Int) (m n : Poly) (r : Ray)
    (ok : diagSlabTests vs ss k m n r = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ diagSlabH x) (hg : 0 ≤ diagSlabG x) :
    diagSlabGoal x (slabRaw (ss.map liftI) x) := by
  unfold diagSlabTests at ok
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
    exact DiagSlab.test_sound _ y ss k m n r ok hy hne hh hg
  · contradiction

#print axioms diagSlabTested
end Cube4Maximum.Subdivision
