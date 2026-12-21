import CrestCheck
set_option maxHeartbeats 1800000
namespace Cube4Maximum.Subdivision
open Sparse

noncomputable section
def rangeH (x : Point ℝ) := 10000*(x 4*x 4)-16641*barS x
def rangeG (x : Point ℝ) := 19600*barS x-10000*(x 4*x 4)
def rangeTriple (x : Point ℝ) (N l j : ℝ) :=
  let S := barS x
  let T := x 4
  let z := 3*j^2*S-l^2
  let B := j^2*((3*S+T^2)*(l^2+3*j^2*S))-12*j^3*((l*T)*S)
  let D := 10000*B-7000*z^2-j^4*(S*((x 0-x 2)^2+(x 3)^2))
  9*((x 0*x 1*x 2*x 3)*D)*T-10000*j^3*((l*S^2)*N)
def rangeGoal (x : Point ℝ) (N : ℝ) : Prop :=
  crestGoal x N ∨ ∃ l j : ℝ, 0 < j ∧ 0 ≤ l ∧ 0 ≤ 20*j*(x 0+x 1+x 2+x 3)-l ∧
    0 ≤ l^2-j^2*barS x ∧ 0 ≤ rangeTriple x N l j
end

namespace RangeCheck
open Bar Crest
def floor (x : Point Poly) := sub (Sparse.scale 10000 (mul (x 4) (x 4))) (Sparse.scale 16641 (S x))
def ceil (x : Point Poly) := sub (Sparse.scale 19600 (S x)) (Sparse.scale 10000 (mul (x 4) (x 4)))
def side3 (x : Point Poly) (l : Poly) (j : Int) :=
  sub (mul l l) (Sparse.scale (j^2) (S x))
def P3 (x : Point Poly) (ss : List Ray) (l : Poly) (j : Int) :=
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let tt := mul (x 4) (x 4)
  let a := Sparse.add (Sparse.scale 3 (S x)) tt
  let b := Sparse.scale (3*j^2) (S x)
  let z := sub b (mul l l)
  let B := sub (Sparse.scale (j^2) (mul a (Sparse.add (mul l l) b)))
    (Sparse.scale (12*j^3) (mul (mul l (x 4)) (S x)))
  let d := sub (x 0) (x 2)
  let D := sub (sub (Sparse.scale 10000 B) (Sparse.scale 7000 (mul z z)))
    (Sparse.scale (j^4) (mul (S x) (Sparse.add (mul d d) (mul (x 3) (x 3)))))
  sub (mul (Sparse.scale 9 (mul prod D)) (x 4))
    (Sparse.scale (10000*j^3) (mul (mul l (mul (S x) (S x))) (N x ss)))

def test (x : Point Poly) (ss : List Ray) (k : Int) (m n l : Poly) (j : Int) (tri : Bool) :=
  decide (0 ≤ k) && check m && check n &&
    (k == 0 || (decide (0 < j) && check l &&
      check (sub (Sparse.scale (20*j) (totalX x)) l) && check (if tri then side3 x l j else side x l j))) &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (if tri then P3 x ss l j else P x ss l j))
      (Sparse.add (mul (floor x) m) (mul (ceil x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem ceil_eval : eval t (ceil x) = rangeG (atPoint x t) := by simp [ceil,rangeG,atPoint]
@[simp] theorem floor_eval : eval t (floor x) = rangeH (atPoint x t) := by simp [floor,rangeH,atPoint]
@[simp] theorem p3_eval (ss : List Ray) (l : Poly) (j : Int) :
    eval t (P3 x ss l j) = rangeTriple (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) (eval t l) j := by
  simp only [P3,rangeTriple,eval_sub,eval_mul,eval_scale,eval_add,s_eval,n_eval]
  unfold atPoint
  push_cast
  simp only [pow_two]

theorem test_sound (ss : List Ray) (k : Int) (m n l : Poly) (j : Int) (tri : Bool)
    (ok : test x ss k m n l j tri = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ rangeH (atPoint x t)) (hg : 0 ≤ rangeG (atPoint x t)) :
    rangeGoal (atPoint x t)
      (num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hk,hm⟩,hn⟩,hs⟩,hp⟩ := ok
  have pos := add_nonneg (mul_nonneg hh (Sparse.sound m hm t ht))
    (mul_nonneg hg (Sparse.sound n hn t ht))
  have h := Sparse.sound _ hp t ht
  rw [eval_sub,eval_add,eval_mul,eval_mul,floor_eval,ceil_eval] at h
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
  · simp only [beq_iff_eq,hz,ite_false,eval_scale] at q
    simp only [beq_iff_eq,hz,Bool.or_eq_true, false_or,
      Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hj,hl⟩,hb⟩,hc⟩ := hs
    cases tri
    · simp only [Bool.false_eq_true,ite_false,Crest.p_eval] at q hc
      refine .inl ⟨eval t l,j,by exact_mod_cast hj,Sparse.sound l hl t ht,?_,?_,?_⟩
      · simpa [totalX,atPoint] using Sparse.sound _ hb t ht
      · simpa [side,totalX,atPoint,pow_two] using Sparse.sound _ hc t ht
      exact nonneg_of_mul_nonneg_right q (by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hz))
    · simp only [ite_true,p3_eval] at q hc
      refine .inr ⟨eval t l,j,by exact_mod_cast hj,Sparse.sound l hl t ht,?_,?_,?_⟩
      · simpa [totalX,atPoint] using Sparse.sound _ hb t ht
      · simpa [side3,pow_two] using Sparse.sound _ hc t ht
      exact nonneg_of_mul_nonneg_right q (by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hz))
end RangeCheck

def rangeTests (vs ss : List Ray) (k : Int) (m n l : Poly) (j : Int) (tri : Bool) :=
  match vs with
  | [a,b,c,d,e] => RangeCheck.test (Bar.rays a b c d e) ss k m n l j tri
  | _ => false

theorem rangeTested (vs ss : List Ray) (k : Int) (m n l : Poly) (j : Int) (tri : Bool)
    (ok : rangeTests vs ss k m n l j tri = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ rangeH x) (hg : 0 ≤ rangeG x) :
    rangeGoal x (num (ss.map liftI) x x x x) := by
  unfold rangeTests at ok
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
    exact RangeCheck.test_sound _ y ss k m n l j tri ok hy hne hh hg
  · contradiction

#print axioms rangeTested
end Cube4Maximum.Subdivision
