import Check
set_option maxHeartbeats 1800000
namespace Cube4Maximum.Subdivision
open Sparse

noncomputable section
def crestH (x : Point ℝ) := 100*(x 4*x 4)-196*barS x
def crestG (x : Point ℝ) := 289*barS x-100*(x 4*x 4)
def crestP (x : Point ℝ) (N l j : ℝ) :=
  let S := barS x
  let T := x 4
  let z := 4*j^2*S-l^2
  let B := j^2*((8*S+6*T^2)*(l^2+4*j^2*S))-4*j^3*((l*T)*(12*S+T^2))
  let D := 10000*B-20000*z^2-j^4*(S*(x 0-x 3)^2)
  4*((x 0*x 1*x 2*x 3)*D)*T-10000*j^3*((l*S^2)*N)
def crestGoal (x : Point ℝ) (N : ℝ) : Prop :=
  ∃ l j : ℝ, 0 < j ∧ 0 ≤ l ∧ 0 ≤ 20*j*(x 0+x 1+x 2+x 3)-l ∧
    0 ≤ 2*l^2+4*j*l*(x 0+x 1+x 2+x 3)-6*j^2*x 4^2 ∧ 0 ≤ crestP x N l j
end

namespace Crest
open Bar
def lower (x : Point Poly) := sub (Sparse.scale 100 (mul (x 4) (x 4))) (Sparse.scale 196 (S x))
def upper (x : Point Poly) := sub (Sparse.scale 289 (S x)) (Sparse.scale 100 (mul (x 4) (x 4)))
def totalX (x : Point Poly) := Sparse.add (Sparse.add (Sparse.add (x 0) (x 1)) (x 2)) (x 3)
def side (x : Point Poly) (l : Poly) (j : Int) :=
  sub (Sparse.add (Sparse.scale 2 (mul l l)) (mul (Sparse.scale (4*j) l) (totalX x)))
    (Sparse.scale (6*j^2) (mul (x 4) (x 4)))
def P (x : Point Poly) (ss : List Ray) (l : Poly) (j : Int) :=
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let tt := mul (x 4) (x 4)
  let a := Sparse.add (Sparse.scale 8 (S x)) (Sparse.scale 6 tt)
  let b := Sparse.scale (4*j^2) (S x)
  let z := sub b (mul l l)
  let B := sub (Sparse.scale (j^2) (mul a (Sparse.add (mul l l) b)))
    (Sparse.scale (4*j^3) (mul (mul l (x 4)) (Sparse.add (Sparse.scale 12 (S x)) tt)))
  let d := sub (x 0) (x 3)
  let D := sub (sub (Sparse.scale 10000 B) (Sparse.scale 20000 (mul z z)))
    (Sparse.scale (j^4) (mul (S x) (mul d d)))
  sub (mul (Sparse.scale 4 (mul prod D)) (x 4))
    (Sparse.scale (10000*j^3) (mul (mul l (mul (S x) (S x))) (N x ss)))

def test (x : Point Poly) (ss : List Ray) (k : Int) (m n l : Poly) (j : Int) :=
  decide (0 ≤ k) && check m && check n &&
    (k == 0 || (decide (0 < j) && check l &&
      check (sub (Sparse.scale (20*j) (totalX x)) l) && check (side x l j))) &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss l j))
      (Sparse.add (mul (lower x) m) (mul (upper x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem upper_eval : eval t (upper x) = crestG (atPoint x t) := by simp [upper,crestG,atPoint]
@[simp] theorem lower_eval : eval t (lower x) = crestH (atPoint x t) := by simp [lower,crestH,atPoint]
@[simp] theorem p_eval (ss : List Ray) (l : Poly) (j : Int) :
    eval t (P x ss l j) = crestP (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) (eval t l) j := by
  simp only [P,crestP,eval_sub,eval_mul,eval_scale,eval_add,s_eval,n_eval]
  unfold atPoint
  push_cast
  simp only [pow_two]

theorem test_sound (ss : List Ray) (k : Int) (m n l : Poly) (j : Int)
    (ok : test x ss k m n l j = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ crestH (atPoint x t)) (hg : 0 ≤ crestG (atPoint x t)) :
    crestGoal (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hk,hm⟩,hn⟩,hs⟩,hp⟩ := ok
  have pos := add_nonneg (mul_nonneg hh (Sparse.sound m hm t ht))
    (mul_nonneg hg (Sparse.sound n hn t ht))
  have h := Sparse.sound _ hp t ht
  rw [eval_sub,eval_add,eval_mul,eval_mul,lower_eval,upper_eval] at h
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
    simp only [beq_iff_eq,hz,Bool.or_eq_true, false_or,
      Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hj,hl⟩,hb⟩,hc⟩ := hs
    refine ⟨eval t l,j,by exact_mod_cast hj,Sparse.sound l hl t ht,?_,?_,?_⟩
    · simpa [totalX,atPoint] using Sparse.sound _ hb t ht
    · simpa [side,totalX,atPoint,pow_two] using Sparse.sound _ hc t ht
    exact nonneg_of_mul_nonneg_right q (by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hz))
end Crest

def crestTests (vs ss : List Ray) (k : Int) (m n l : Poly) (j : Int) :=
  match vs with
  | [a,b,c,d,e] => Crest.test (Bar.rays a b c d e) ss k m n l j
  | _ => false

theorem crestTested (vs ss : List Ray) (k : Int) (m n l : Poly) (j : Int)
    (ok : crestTests vs ss k m n l j = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ crestH x) (hg : 0 ≤ crestG x) :
    crestGoal x (num (ss.map liftI) x x x x) := by
  unfold crestTests at ok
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
    exact Crest.test_sound _ y ss k m n l j ok hy hne hh hg
  · contradiction

#print axioms crestTested
end Cube4Maximum.Subdivision
