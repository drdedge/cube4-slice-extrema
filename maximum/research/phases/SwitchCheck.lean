import FloorCheck
namespace Cube4Maximum.Subdivision
open Sparse
set_option maxHeartbeats 3000000
noncomputable section
def switchH (w : Bool) (x : Point ℝ) :=
  if w then 10000*(x 4*x 4)-10201*barS x else 100000*(x 4*x 4)-68629*barS x
def switchG (w : Bool) (x : Point ℝ) :=
  if w then 121*barS x-100*(x 4*x 4) else 10201*barS x-10000*(x 4*x 4)
def switchP (i : Nat) (x : Point ℝ) (N l : ℝ) :=
  let s := barS x
  let t := x 4
  let A := x 0*x 1*x 2*x 3
  if i = 2 then
    96*A*(100000*(1000*l*(2*s+t*t)-t*(2000000*s+l*l))-1000*l*(x 2*x 2))-100000000*l*s*N
  else if i = 3 then
    12*A*(100000*(18000*l*s*(s+t*t)-t*(9*s+t*t)*(3000000*s+l*l))-
      1000*l*s*((x 0-x 2)^2+x 3^2))-100000000*l*s^2*N
  else floorP x N l
def switchGoal (w : Bool) (x : Point ℝ) (N : ℝ) : Prop :=
  ∃ i : Nat, (i = 2 ∨ w = true) ∧ ∃ r : Ray, diagSlabNorm r ≤ 4000000 ∧
    x 0 ≤ diagSlabL x r ∧ 0 ≤ switchP i x N (diagSlabL x r)
end
namespace SwitchCert
open Bar DiagSlab
def upper (w : Bool) (x : Point Poly) :=
  if w then sub (Sparse.scale 10000 (mul (x 4) (x 4))) (Sparse.scale 10201 (S x))
  else sub (Sparse.scale 100000 (mul (x 4) (x 4))) (Sparse.scale 68629 (S x))
def lower (w : Bool) (x : Point Poly) :=
  if w then sub (Sparse.scale 121 (S x)) (Sparse.scale 100 (mul (x 4) (x 4)))
  else sub (Sparse.scale 10201 (S x)) (Sparse.scale 10000 (mul (x 4) (x 4)))
def P (i : Nat) (x : Point Poly) (ss : List Ray) (r : Ray) :=
  let l := L x r
  let t := x 4
  let u := mul t t
  let s := S x
  let p := mul (mul (x 0) (x 1)) (mul (x 2) (x 3))
  let d := sub (x 0) (x 2)
  if i = 2 then
    let b := sub (mul (Sparse.scale 1000 l) (Sparse.add (Sparse.scale 2 s) u))
      (mul t (Sparse.add (Sparse.scale 2000000 s) (mul l l)))
    sub (mul (Sparse.scale 96 p) (sub (Sparse.scale 100000 b)
      (mul (Sparse.scale 1000 l) (mul (x 2) (x 2)))))
      (mul (mul (Sparse.scale 100000000 l) s) (Slab.raw x ss))
  else if i = 3 then
    let b := sub (mul (Sparse.scale 18000 l) (mul s (Sparse.add s u)))
      (mul (mul t (Sparse.add (Sparse.scale 9 s) u)) (Sparse.add (Sparse.scale 3000000 s) (mul l l)))
    sub (mul (Sparse.scale 12 p) (sub (Sparse.scale 100000 b)
      (mul (mul (Sparse.scale 1000 l) s) (Sparse.add (mul d d) (mul (x 3) (x 3))))))
      (mul (mul (Sparse.scale 100000000 l) (mul s s)) (Slab.raw x ss))
  else FloorCert.P x ss r
def test (x : Point Poly) (ss : List Ray) (w : Bool) (i : Nat) (k : Int) (m n : Poly) (r : Ray) :=
  decide (i = 2 ∨ w = true) && decide (diagSlabNorm r ≤ 4000000) && check (sub (L x r) (x 0)) && decide (0 ≤ k) && check m && check n &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P i x ss r))
      (Sparse.add (mul (upper w x) m) (mul (lower w x) n)))

variable (x : Point Poly) (t : Point ℝ)
@[simp] theorem upper_eval (w : Bool) : eval t (upper w x) = switchH w (atPoint x t) := by
  cases w <;> simp [upper,switchH,atPoint]
@[simp] theorem lower_eval (w : Bool) : eval t (lower w x) = switchG w (atPoint x t) := by
  cases w <;> simp [lower,switchG,atPoint]
@[simp] theorem p_eval (i : Nat) (ss : List Ray) (r : Ray) :
    eval t (P i x ss r) = switchP i (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) (diagSlabL (atPoint x t) r) := by
  simp only [P,switchP]
  split
  · simp only [eval_sub,eval_mul,eval_scale,l_eval,s_eval,Slab.raw_eval,eval_add]
    unfold atPoint
    push_cast
    ring
  split
  · simp only [eval_sub,eval_mul,eval_scale,l_eval,s_eval,Slab.raw_eval,eval_add]
    unfold atPoint
    push_cast
    ring
  exact FloorCert.p_eval _ _ _ _

theorem test_sound (ss : List Ray) (w : Bool) (i : Nat) (k : Int) (m n : Poly) (r : Ray)
    (ok : test x ss w i k m n r = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ switchH w (atPoint x t)) (hg : 0 ≤ switchG w (atPoint x t)) :
    switchGoal w (atPoint x t)
      (slabRaw (ss.map liftI) (atPoint x t)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hi,hc⟩,hl⟩,hk⟩,hm⟩,hn⟩,hp⟩ := ok
  refine ⟨i,hi,r,hc,?_,?_⟩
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
end SwitchCert

def switchTests (vs ss : List Ray) (w : Bool) (i : Nat) (k : Int) (m n : Poly) (r : Ray) :=
  match vs with
  | [a,b,c,d,e] => SwitchCert.test (Bar.rays a b c d e) ss w i k m n r
  | _ => false

theorem switchTested (vs ss : List Ray) (w : Bool) (i : Nat) (k : Int) (m n : Poly) (r : Ray)
    (ok : switchTests vs ss w i k m n r = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ switchH w x) (hg : 0 ≤ switchG w x) :
    switchGoal w x (slabRaw (ss.map liftI) x) := by
  unfold switchTests at ok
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
    exact SwitchCert.test_sound _ y ss w i k m n r ok hy hne hh hg
  · contradiction

#print axioms switchTested
end Cube4Maximum.Subdivision
