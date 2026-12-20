import SlabCheck
set_option maxHeartbeats 1400000
namespace Cube4Maximum.Subdivision
open Sparse
noncomputable section
def highH (x : Point ℝ) := 100*(x 4*x 4) - 90*barS x
def highG (x : Point ℝ) := barS x - x 4*x 4
def highP (x : Point ℝ) (N : ℝ) :=
  barS x*N - (x 0*x 1*x 2*x 3)*(96*highG x+x 2*x 2)
end

namespace High
open Bar
def lower (x : Point Poly) := sub (Sparse.scale 100 (mul (x 4) (x 4))) (Sparse.scale 90 (S x))
def upper (x : Point Poly) := sub (S x) (mul (x 4) (x 4))
def P (x : Point Poly) (ss : List Ray) :=
  let prod := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  sub (mul (S x) (Slab.raw x ss))
    (mul prod (Sparse.add (Sparse.scale 96 (upper x)) (mul (x 2) (x 2))))

/-- Weighted squares capture zeros inside a cone without cutting at their roots. -/
def squares : List (Poly × Poly) → Poly
  | [] => []
  | (w,p)::rest => Sparse.add (mul w (mul p p)) (squares rest)

theorem squares_nonneg (z : List (Poly × Poly)) (ok : z.all (fun u => check u.1) = true)
    (t : Point ℝ) (ht : ∀ i, 0 ≤ t i) : 0 ≤ eval t (squares z) := by
  induction z with
  | nil => simp [squares,eval]
  | cons a z ih =>
    rcases a with ⟨w,p⟩
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [squares,eval_add,eval_mul,eval_mul]
    exact add_nonneg (mul_nonneg (Sparse.sound w ok.1 t ht) (mul_self_nonneg _)) (ih ok.2)

def test (x : Point Poly) (ss : List Ray) (k : Int) (m n : Poly) (z : List (Poly × Poly)) :=
  decide (0 ≤ k) && check m && check n && z.all (fun u => check u.1) &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss))
      (Sparse.add (Sparse.add (mul (lower x) m) (mul (upper x) n)) (squares z)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem lower_eval : eval t (lower x) = highH (atPoint x t) := by simp [lower,highH,atPoint]
@[simp] theorem upper_eval : eval t (upper x) = highG (atPoint x t) := by simp [upper,highG,atPoint]
@[simp] theorem p_eval (ss : List Ray) :
    eval t (P x ss) = highP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [P,highP,eval_sub,eval_mul,eval_scale,eval_add,s_eval,upper_eval,Slab.raw_eval]
  unfold atPoint
  push_cast
  rfl

theorem test_sound (ss : List Ray) (k : Int) (m n : Poly) (z : List (Poly × Poly))
    (ok : test x ss k m n z = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ highH (atPoint x t)) (hg : 0 ≤ highG (atPoint x t)) :
    0 ≤ highP (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hk,hm⟩,hn⟩,hzs⟩,hp⟩ := ok
  have pos := add_nonneg (mul_nonneg hh (Sparse.sound m hm t ht))
    (mul_nonneg hg (Sparse.sound n hn t ht))
  have h := Sparse.sound _ hp t ht
  rw [eval_sub,eval_add,eval_add,eval_mul,eval_mul,lower_eval,upper_eval] at h
  have q := (add_nonneg pos (squares_nonneg z hzs t ht)).trans (sub_nonneg.mp h)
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
end High

def highTests (vs ss : List Ray) (k : Int) (m n : Poly) (z : List (Poly × Poly)) :=
  match vs with
  | [a,b,c,d,e] => High.test (Bar.rays a b c d e) ss k m n z
  | _ => false

theorem highTested (vs ss : List Ray) (k : Int) (m n : Poly) (z : List (Poly × Poly))
    (ok : highTests vs ss k m n z = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ highH x) (hg : 0 ≤ highG x) :
    0 ≤ highP x (slabRaw (ss.map liftI) x) := by
  unfold highTests at ok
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
    exact High.test_sound _ y ss k m n z ok hy hne hh hg
  · contradiction

#print axioms highTested
end Cube4Maximum.Subdivision
