import Check
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section
def midMinH (x : Point ℝ) := 256*barS x - 625*(x 4*x 4)
def midMinG (x : Point ℝ) := 100*(x 4*x 4) - 17*barS x
def midMinP (x : Point ℝ) (N r : ℝ) :=
  let u := 100*(x 0+x 1)+r*(x 2+x 3)
  200*u*barS x*N - x 4*(48*(20000*barS x+u*u-200*u*x 4)+100*(x 2*x 2))*(x 0*x 1*x 2*x 3)
end

namespace MidMin
open Bar
def upper (x : Point Poly) := sub (Sparse.scale 256 (S x)) (Sparse.scale 625 (mul (x 4) (x 4)))
def lower (x : Point Poly) := sub (Sparse.scale 100 (mul (x 4) (x 4))) (Sparse.scale 17 (S x))
def P (x : Point Poly) (ss : List Ray) (r : Int) :=
  let u := Sparse.add (Sparse.scale 100 (Sparse.add (x 0) (x 1)))
    (Sparse.scale r (Sparse.add (x 2) (x 3)))
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let a := sub (Sparse.add (Sparse.scale 20000 (S x)) (mul u u)) (mul (Sparse.scale 200 u) (x 4))
  let b := Sparse.add (Sparse.scale 48 a) (Sparse.scale 100 (mul (x 2) (x 2)))
  sub (mul (mul (Sparse.scale 200 u) (S x)) (N x ss)) (mul (mul (x 4) b) prod)

def test (x : Point Poly) (ss : List Ray) (r k : Int) (m n : Poly) :=
  decide (0 ≤ k) && check m && check n &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss r))
      (Sparse.add (mul (upper x) m) (mul (lower x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem upper_eval : eval t (upper x) = midMinH (atPoint x t) := by simp [upper,midMinH,atPoint]
@[simp] theorem lower_eval : eval t (lower x) = midMinG (atPoint x t) := by simp [lower,midMinG,atPoint]
@[simp] theorem p_eval (ss : List Ray) (r : Int) :
    eval t (P x ss r) = midMinP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) r := by
  simp only [P,midMinP,eval_sub,eval_mul,eval_scale,eval_add,s_eval,n_eval]
  unfold atPoint
  push_cast
  rfl

theorem test_sound (ss : List Ray) (r k : Int) (m n : Poly)
    (ok : test x ss r k m n = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ midMinH (atPoint x t)) (hg : 0 ≤ midMinG (atPoint x t)) :
    0 ≤ midMinP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) r := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hk,hm⟩,hn⟩,hp⟩ := ok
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
end MidMin

def midMinTests (vs ss : List Ray) (r k : Int) (m n : Poly) :=
  match vs with
  | [a,b,c,d,e] => MidMin.test (Bar.rays a b c d e) ss r k m n
  | _ => false

theorem midMinTested (vs ss : List Ray) (r k : Int) (m n : Poly)
    (ok : midMinTests vs ss r k m n = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ midMinH x) (hg : 0 ≤ midMinG x) :
    ∃ r : ℝ, 0 ≤ midMinP x (num (ss.map liftI) x x x x) r := by
  refine ⟨↑r, ?_⟩
  unfold midMinTests at ok
  split at ok
  · rename_i a b c d e
    simp only [List.map_cons,List.map_nil,InCone] at hx
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r₁,hr,_,⟨s,hs,_,⟨t,ht,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := hx
    let y : Point ℝ := ![p,q,r₁,s,t]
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
    exact MidMin.test_sound _ y ss r k m n ok hy hne hh hg
  · contradiction

#print axioms midMinTested
end Cube4Maximum.Subdivision
