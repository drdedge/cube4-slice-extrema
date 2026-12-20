import Check

namespace Cube4Maximum.Subdivision
open Sparse
set_option maxHeartbeats 2000000

noncomputable section
def restH (x : Point ℝ) (lo : ℕ) := 10000*(x 4*x 4) - lo*barS x
def restG (x : Point ℝ) (hi : ℕ) := hi*barS x - 10000*(x 4*x 4)
def restError (x : Point ℝ) (r : ℕ) :=
  if r = 2 then (x 0-x 1)^2+(x 2)^2
  else if r = 3 then (x 0-x 2)^2+(x 3)^2 else (x 0-x 3)^2

def restB (S T l : ℝ) (r : ℕ) :=
  let z := (r*10000*S-l^2)^2
  if r = 2 then 500000*(S*((l^2+20000*S)-200*(l*T)))-4*z
  else if r = 3 then 6250000*(3*((3*S+T^2)*(l^2+30000*S))-3600*(S*(l*T)))-400*z
  else 90000*((4*S-6*T^2)*(l^2+40000*S)+1200*(l*(T*T^2)))+2*z

def restScale (r : ℕ) : ℤ := if r = 2 then 100 else if r = 3 then 10000 else 108

def restGoal (x : Point ℝ) (N : ℝ) : Prop :=
  ∃ (r : ℕ) (l : ℝ), (r=2 ∨ r=3 ∨ r=4) ∧ 0 ≤ l ∧
    10000*barS x ≤ l^2 ∧ l^2 ≤ (if r=4 then 160000 else 40000)*barS x ∧
    ∃ n : ℝ, N = x 4*n ∧
    0 ≤ 10000*((restScale r:ℝ)*1000000*(l*(barS x^2*n)) -
      48*((x 0*x 1*x 2*x 3)*restB (barS x) (x 4) l r)) -
      48*restScale r*100000000*((x 0*x 1*x 2*x 3)*(barS x*restError x r))
end

namespace Rest
open Bar

def raw (x : Point Poly) : List Ray → Poly
  | [] => []
  | s::ss =>
    let w := sub (Sparse.add (Sparse.add (Sparse.add (Sparse.scale (s 0) (x 0))
      (Sparse.scale (s 1) (x 1))) (Sparse.scale (s 2) (x 2))) (Sparse.scale (s 3) (x 3))) (x 4)
    Sparse.add (Sparse.scale (s 0*s 1*s 2*s 3) (mul w (mul w w))) (raw x ss)

def square (a : Poly) := mul a a
def err (x : Point Poly) (r : ℕ) :=
  if r = 2 then Sparse.add (square (sub (x 0) (x 1))) (square (x 2))
  else if r = 3 then Sparse.add (square (sub (x 0) (x 2))) (square (x 3))
  else square (sub (x 0) (x 3))

def B (s T l : Poly) (r : ℕ) :=
  let z := square (sub (Sparse.scale (r*10000) s) (square l))
  if r = 2 then sub (Sparse.scale 500000 (mul s
    (sub (Sparse.add (square l) (Sparse.scale 20000 s)) (Sparse.scale 200 (mul l T))))) (Sparse.scale 4 z)
  else if r = 3 then sub (Sparse.scale 6250000
    (sub (Sparse.scale 3 (mul (Sparse.add (Sparse.scale 3 s) (square T))
      (Sparse.add (square l) (Sparse.scale 30000 s)))) (Sparse.scale 3600 (mul s (mul l T)))))
    (Sparse.scale 400 z)
  else Sparse.add (Sparse.scale 90000 (Sparse.add (mul (sub (Sparse.scale 4 s)
    (Sparse.scale 6 (square T))) (Sparse.add (square l) (Sparse.scale 40000 s)))
    (Sparse.scale 1200 (mul l (mul T (square T)))))) (Sparse.scale 2 z)

def P (x : Point Poly) (ss : List Ray) (l : Poly) (r : ℕ) :=
  let F := mul l (mul (S x) (mul (S x) (raw x ss)))
  let prod := fun p => mul (x 0) (mul (x 1) (mul (x 2) (mul (x 3) p)))
  sub (Sparse.scale 10000 (sub (Sparse.scale (restScale r*1000000) F)
    (Sparse.scale 48 (prod (B (S x) (x 4) l r)))))
    (Sparse.scale (48*restScale r*100000000) (prod (mul (S x) (err x r))))

def lower (x : Point Poly) (lo : ℕ) :=
  sub (Sparse.scale 10000 (square (x 4))) (Sparse.scale lo (S x))
def upper (x : Point Poly) (hi : ℕ) :=
  sub (Sparse.scale hi (S x)) (Sparse.scale 10000 (square (x 4)))

def side (x : Point Poly) (l : Poly) (r : ℕ) :=
  decide (r=2 ∨ r=3 ∨ r=4) && check l &&
  check (sub (square l) (Sparse.scale 10000 (S x))) &&
  check (sub (Sparse.scale (if r=4 then 160000 else 40000) (S x)) (square l))

def test (x : Point Poly) (ss : List Ray) (lo hi r : ℕ) (k : Int) (m n l : Poly) :=
  decide (0 ≤ k) && check m && check n && (k == 0 || side x l r) &&
    check (sub (if k == 0 then Sparse.scale (-1) Bar.sq else Sparse.scale k (P x ss l r))
      (Sparse.add (mul (lower x lo) m) (mul (upper x hi) n)))

variable (x : Point Poly) (t : Point ℝ)

theorem raw_eval (ss : List Ray) :
    num (ss.map liftI) (atPoint x t) (atPoint x t) (atPoint x t) (atPoint x t) =
      atPoint x t 4 * eval t (raw x ss) := by
  induction ss with
  | nil => simp [num,raw,eval]
  | cons s ss ih =>
    simp only [raw,List.map_cons,num,term,wall,eval_add,eval_sub,eval_scale,eval_mul,ih]
    unfold liftI atPoint
    push_cast
    ring

@[simp] theorem lower_eval (lo : ℕ) : eval t (lower x lo) = restH (atPoint x t) lo := by
  simp [lower,square,restH,atPoint]
@[simp] theorem upper_eval (hi : ℕ) : eval t (upper x hi) = restG (atPoint x t) hi := by
  simp [upper,square,restG,atPoint]

theorem err_eval (r : ℕ) : eval t (err x r) = restError (atPoint x t) r := by
  unfold err restError
  split_ifs <;> simp [square,atPoint,pow_two]

theorem B_eval (s T l : Poly) (r : ℕ) :
    eval t (B s T l r) = restB (eval t s) (eval t T) (eval t l) r := by
  unfold B restB
  split_ifs <;> simp [square,pow_two]

theorem test_sound (ss : List Ray) (lo hi r : ℕ) (k : Int) (m n l : Poly)
    (ok : test x ss lo hi r k m n l = true) (ht : ∀ i, 0 ≤ t i) (hne : t ≠ zero)
    (hh : 0 ≤ restH (atPoint x t) lo) (hg : 0 ≤ restG (atPoint x t) hi) :
    restGoal (atPoint x t)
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
  · simp only [beq_iff_eq,hz,ite_false,eval_scale] at q
    simp only [beq_iff_eq,hz,Bool.or_eq_true,false_or,side,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hr,hl⟩,hb⟩,hc⟩ := hs
    refine ⟨r, eval t l, hr,Sparse.sound l hl t ht,?_,?_,eval t (raw x ss),raw_eval x t ss,?_⟩
    · simpa [square,pow_two] using Sparse.sound _ hb t ht
    · split_ifs at hc ⊢ <;> simpa [square,pow_two] using Sparse.sound _ hc t ht
    · have hP := nonneg_of_mul_nonneg_right q (by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hz))
      simp only [P,eval_sub,eval_scale,eval_mul,s_eval,B_eval,err_eval] at hP
      unfold atPoint at *
      push_cast at hP
      convert hP using 1
      ring
end Rest

def restTests (vs ss : List Ray) (lo hi r : ℕ) (k : Int) (m n l : Poly) :=
  match vs with
  | [a,b,c,d,e] => Rest.test (Bar.rays a b c d e) ss lo hi r k m n l
  | _ => false

theorem restTested (vs ss : List Ray) (lo hi rank : ℕ) (k : Int) (m n l : Poly)
    (ok : restTests vs ss lo hi rank k m n l = true) (x : Point ℝ)
    (hx : InCone (vs.map liftI) x) (hn : x ≠ zero)
    (hh : 0 ≤ restH x lo) (hg : 0 ≤ restG x hi) :
    restGoal x (num (ss.map liftI) x x x x) := by
  unfold restTests at ok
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
    exact Rest.test_sound _ y ss lo hi rank k m n l ok hy hne hh hg
  · contradiction

#print axioms restTested
end Cube4Maximum.Subdivision
