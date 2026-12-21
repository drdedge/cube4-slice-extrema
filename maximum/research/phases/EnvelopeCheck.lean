import DiagSlabCheck
import HighCheck
namespace Cube4Maximum.Subdivision
open Sparse
set_option maxHeartbeats 2400000

noncomputable section
def envH (w : Nat) (x : Point ℝ) :=
  (if w = 2 then 1000000 else 10000)*(x 4*x 4)-(if w = 0 then 289 else if w = 1 then 6724 else 687091)*barS x
def envG (w : Nat) (x : Point ℝ) :=
  (if w = 0 then 529 else if w = 1 then 687091 else 9025)*barS x-(if w = 1 then 1000000 else 10000)*(x 4*x 4)

def envPair (w : Nat) (x : Point ℝ) (N : ℝ) :=
  if w ≠ 0 then 100*highP x N+99*(x 0*x 1*x 2*x 3)*(x 2*x 2)
  else slabP x N*(x 0+x 1)

def envDiag (w : Nat) (x : Point ℝ) (N : ℝ) (r : Ray) :=
  let l := diagSlabL x r
  let t := x 4
  let S := barS x
  let p := x 0*x 1*x 2*x 3
  let B := 1000000*(t*l*(8*S-4*t^2)+300*t^4) +
    (40000*S-l^2)*((if w = 0 then 1970 else if w = 1 then 10882 else 10400)*S+(if w ≠ 0 then 0 else 46715)*t^2) - 10000*(S*(x 0-x 3)^2)
  16*(p*B) - 100000000*(S^2*(192*p-N))


def envLine (x : Point ℝ) (N : ℝ) :=
  10000*envPair 1 x N+(x 0*x 1*x 2*x 3)*
    (192*120927*barS x-192*176000*(x 4*x 4))

def envGoal (w : Nat) (x : Point ℝ) (N : ℝ) : Prop :=
  0 ≤ envPair w x N ∨ (w = 1 ∧ 0 ≤ envLine x N) ∨
    ∃ r : Ray, diagSlabNorm r ≤ 40000 ∧ 0 ≤ diagSlabL x r ∧ 0 ≤ envDiag w x N r
end

namespace Envelope
open Bar DiagSlab
def lo (w : Nat) (x : Point Poly) :=
  sub (Sparse.scale (if w = 2 then 1000000 else 10000) (mul (x 4) (x 4))) (Sparse.scale (if w = 0 then 289 else if w = 1 then 6724 else 687091) (S x))
def hi (w : Nat) (x : Point Poly) :=
  sub (Sparse.scale (if w = 0 then 529 else if w = 1 then 687091 else 9025) (S x)) (Sparse.scale (if w = 1 then 1000000 else 10000) (mul (x 4) (x 4)))
def pair (w : Nat) (x : Point Poly) (ss : List Ray) :=
  if w ≠ 0 then
    let p := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
    Sparse.add (Sparse.scale 100 (High.P x ss))
      (mul (Sparse.scale 99 p) (mul (x 2) (x 2)))
  else mul (Slab.P x ss) (Sparse.add (x 0) (x 1))

def diag (w : Nat) (x : Point Poly) (ss : List Ray) (r : Ray) :=
  let l := L x r
  let T := x 4
  let T2 := mul T T
  let e := sub (Sparse.scale 40000 (S x)) (mul l l)
  let d := sub (x 0) (x 3)
  let p := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  let R := Sparse.add (mul (mul T l) (sub (Sparse.scale 8 (S x)) (Sparse.scale 4 T2)))
    (Sparse.scale 300 (mul T2 T2))
  let B := sub (Sparse.add (Sparse.scale 1000000 R)
    (mul e (Sparse.add (Sparse.scale (if w = 0 then 1970 else if w = 1 then 10882 else 10400) (S x)) (Sparse.scale (if w ≠ 0 then 0 else 46715) T2))))
    (Sparse.scale 10000 (mul (S x) (mul d d)))
  sub (Sparse.scale 16 (mul p B))
    (Sparse.scale 100000000 (mul (mul (S x) (S x)) (sub (Sparse.scale 192 p) (Slab.raw x ss))))


def line (x : Point Poly) (ss : List Ray) :=
  let p := mul (mul (mul (x 0) (x 1)) (x 2)) (x 3)
  Sparse.add (Sparse.scale 10000 (pair 1 x ss))
    (mul p (sub (Sparse.scale (192*120927) (S x))
      (Sparse.scale (192*176000) (mul (x 4) (x 4)))))

def test (x : Point Poly) (ss : List Ray) (w i : Nat) (k : Int) (m n : Poly) (r : Ray)
    (z : List (Poly × Poly)) :=
  decide (diagSlabNorm r ≤ 40000) && check (L x r) && decide (0 ≤ k) && check m && check n &&
    z.all (fun u => check u.1) &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k
      (if i = 0 then pair w x ss else if w = 1 ∧ i = 1 then line x ss else diag w x ss r))
      (Sparse.add (Sparse.add (mul (lo w x) m) (mul (hi w x) n)) (High.squares z)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem lo_eval (w : Nat) : eval t (lo w x) = envH w (atPoint x t) := by
  unfold lo envH
  split_ifs <;> simp [atPoint]
@[simp] theorem hi_eval (w : Nat) : eval t (hi w x) = envG w (atPoint x t) := by
  unfold hi envG
  split_ifs <;> simp [atPoint]

@[simp] theorem pair_eval (ss : List Ray) (w : Nat) :
    eval t (pair w x ss) = envPair w (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  unfold pair envPair
  split <;> simp [atPoint]

@[simp] theorem line_eval (ss : List Ray) :
    eval t (line x ss) = envLine (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [line,envLine,eval_add,eval_mul,eval_sub,eval_scale,pair_eval,s_eval]
  unfold atPoint
  push_cast
  ring

@[simp] theorem diag_eval (w : Nat) (ss : List Ray) (r : Ray) :
    eval t (diag w x ss r) = envDiag w (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) r := by
  simp only [diag,envDiag,eval_sub,eval_mul,eval_scale,eval_add,l_eval,s_eval,Slab.raw_eval]
  unfold atPoint
  split_ifs <;> push_cast <;> ring

theorem test_sound (ss : List Ray) (w i : Nat) (k : Int) (m n : Poly) (r : Ray) (z : List (Poly × Poly))
    (ok : test x ss w i k m n r z = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ envH w (atPoint x t)) (hg : 0 ≤ envG w (atPoint x t)) :
    envGoal w (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hc,hl⟩,hk⟩,hm⟩,hn⟩,hzs⟩,hp⟩ := ok
  have pos := add_nonneg (mul_nonneg hh (Sparse.sound m hm t ht))
    (mul_nonneg hg (Sparse.sound n hn t ht))
  have h := Sparse.sound _ hp t ht
  rw [eval_sub,eval_add,eval_add,eval_mul,eval_mul,lo_eval,hi_eval] at h
  have q := (add_nonneg pos (High.squares_nonneg z hzs t ht)).trans (sub_nonneg.mp h)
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
    have q' := nonneg_of_mul_nonneg_right q (by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hz))
    split at q'
    · rw [pair_eval] at q'
      exact .inl q'
    split at q'
    · rename_i hwi
      rw [line_eval] at q'
      exact .inr (.inl ⟨hwi.1,q'⟩)
    · rw [diag_eval] at q'
      exact .inr (.inr ⟨r,hc,by simpa only [l_eval] using Sparse.sound _ hl t ht,q'⟩)
end Envelope

def envTests (vs ss : List Ray) (w i : Nat) (k : Int) (m n : Poly) (r : Ray) (z : List (Poly × Poly)) :=
  match vs with
  | [a,b,c,d,e] => Envelope.test (Bar.rays a b c d e) ss w i k m n r z
  | _ => false

theorem envTested (vs ss : List Ray) (w i : Nat) (k : Int) (m n : Poly) (r : Ray) (z : List (Poly × Poly))
    (ok : envTests vs ss w i k m n r z = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ envH w x) (hg : 0 ≤ envG w x) :
    envGoal w x (slabRaw (ss.map liftI) x) := by
  unfold envTests at ok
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
    exact Envelope.test_sound _ y ss w i k m n r z ok hy hne hh hg
  · contradiction

#print axioms envTested
end Cube4Maximum.Subdivision
