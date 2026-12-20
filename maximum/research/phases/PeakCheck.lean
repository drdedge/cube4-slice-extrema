import Check
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section
def peakH (x : Point ℝ) := 13*(x 4*x 4)-barS x
def peakG (x : Point ℝ) := barS x-x 4*x 4
def peakP (x : Point ℝ) (N : ℝ) :=
  let u := 3*(x 0+x 1)+(x 2+x 3)
  let T := x 4
  let B := (u+3*T)^2+18*(barS x-T*T)
  1000*(576*u*(x 0*x 1*x 2*x 3)*T - B*N)*(u*u*u) - (x 0*x 1*x 2*x 3)*(x 2*x 2)*peakH x*T
end

namespace Peak
open Bar
def upper (x : Point Poly) := sub (Sparse.scale 13 (mul (x 4) (x 4))) (S x)
def lower (x : Point Poly) := sub (S x) (mul (x 4) (x 4))
def P (x : Point Poly) (ss : List Ray) :=
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let u := Sparse.add (Sparse.scale 3 (Sparse.add (x 0) (x 1))) (Sparse.add (x 2) (x 3))
  let w := Sparse.add u (Sparse.scale 3 (x 4))
  let b := Sparse.add (mul w w) (Sparse.scale 18 (sub (S x) (mul (x 4) (x 4))))
  sub (mul (Sparse.scale 1000 (sub (mul (mul (Sparse.scale 576 u) prod) (x 4))
    (mul b (N x ss)))) (mul (mul u u) u)) (mul (mul (mul prod (mul (x 2) (x 2))) (upper x)) (x 4))
def test (x : Point Poly) (ss : List Ray) (k : Int) (m n : Poly) :=
  decide (0 ≤ k) && check m && check n &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss))
      (Sparse.add (mul (upper x) m) (mul (lower x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem upper_eval : eval t (upper x) = peakH (atPoint x t) := by simp [upper,peakH,atPoint]
@[simp] theorem lower_eval : eval t (lower x) = peakG (atPoint x t) := by simp [lower,peakG,atPoint]
@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = peakP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [P,peakP,eval_sub,eval_mul,eval_scale,eval_add,upper_eval,s_eval,n_eval,pow_two]
  unfold atPoint
  push_cast
  rfl

theorem test_sound (ss : List Ray) (k : Int) (m n : Poly)
    (ok : test x ss k m n = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ peakH (atPoint x t)) (hg : 0 ≤ peakG (atPoint x t)) :
    0 ≤ peakP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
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
end Peak

def peakTests (vs ss : List Ray) (k : Int) (m n : Poly) :=
  match vs with
  | [a,b,c,d,e] => Peak.test (Bar.rays a b c d e) ss k m n
  | _ => false

theorem peakTested (vs ss : List Ray) (k : Int) (m n : Poly)
    (ok : peakTests vs ss k m n = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ peakH x) (hg : 0 ≤ peakG x) :
    0 ≤ peakP x (num (ss.map liftI) x x x x) := by
  unfold peakTests at ok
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
    exact Peak.test_sound _ y ss k m n ok hy hne hh hg
  · contradiction

#print axioms peakTested
end Cube4Maximum.Subdivision
