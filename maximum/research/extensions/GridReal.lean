import Offset
import Grid

namespace Cube4Maximum.Grid
noncomputable section

def signed (q : ℕ) : List ℝ → ℝ → ℝ
  | [], x => max x 0 ^ q
  | a::v, x => signed q v (x+a) - signed q v (x-a)

private theorem enclosure (q : ℕ) (r : ℤ) (s : ℝ)
    (lo : (r : ℝ) ≤ 10^12*s) (hi : 10^12*s ≤ (r : ℝ)+1)
    (v : List ℕ) (x : ℤ) :
    let z := (10^14:ℝ)^q * signed q (v.map (↑)) (x-27/100*s)
    (bound q r v x false : ℝ) ≤ z ∧ z ≤ (bound q r v x true : ℝ) := by
  dsimp only
  induction v generalizing x with
  | nil =>
    simp only [bound, signed, List.map_nil, Bool.false_eq_true, ↓reduceIte,
      Int.cast_pow, Int.cast_max, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_zero, Int.cast_add, Int.cast_one, ← mul_pow,
      mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 10^14 by positivity), mul_zero]
    constructor
    · apply pow_le_pow_left₀ (le_max_right _ _)
      exact max_le_max (by linarith) le_rfl
    · apply pow_le_pow_left₀ (le_max_right _ _)
      exact max_le_max (by linarith) le_rfl
  | cons a v ih =>
    have p := ih (x+a)
    have m := ih (x-a)
    rw [Int.cast_add, Int.cast_natCast, show (x:ℝ)+a-27/100*s = x-27/100*s+a by ring] at p
    rw [Int.cast_sub, Int.cast_natCast, show (x:ℝ)-a-27/100*s = x-27/100*s-a by ring] at m
    simp only [bound, List.map_cons, signed, Int.cast_sub, Bool.not_false, Bool.not_true, mul_sub]
    exact ⟨sub_le_sub p.1 m.2, sub_le_sub p.2 m.1⟩

def length5 (a b c d e : ℕ) : ℝ :=
  Real.sqrt ((a:ℝ)^2 + (b:ℝ)^2 + (c:ℝ)^2 + (d:ℝ)^2 + (e:ℝ)^2)

def sectionValue (a b c d e : ℕ) : ℝ :=
  let s := length5 a b c d e
  s * (signed 4 [a,b,c,d,e] (-(27/100*s)) / (384*a*b*c*d*e))

def slabValue (a b c d e : ℕ) : ℝ :=
  1 - signed 5 [a,b,c,d,e] (-(27/100*length5 a b c d e)) / (1920*a*b*c*d*e)

set_option maxHeartbeats 1200000 in
theorem test_sound (a b c d e r : ℕ) (diag : Bool)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (ok : test a b c d e r diag = true) :
    if diag then
      121655/100000 < sectionValue a b c d e ∧ 35039/100000 < slabValue a b c d e
    else
      1 < sectionValue a b c d e ∧ sectionValue a b c d e < 121655/100000 ∧
      27/100 < slabValue a b c d e ∧ slabValue a b c d e < 35039/100000 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨l,h⟩,ok⟩ := ok
  let s := length5 a b c d e
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have sq : s^2 = (a:ℝ)^2 + (b:ℝ)^2 + (c:ℝ)^2 + (d:ℝ)^2 + (e:ℝ)^2 :=
    Real.sq_sqrt (by positivity)
  have lo : (r:ℝ) ≤ 10^12*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq]
    have l' := Nat.cast_le (α := ℝ) |>.mpr l
    push_cast at l'
    linarith
  have hi : 10^12*s ≤ (r:ℝ)+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq]
    have h' := Nat.cast_lt (α := ℝ) |>.mpr h
    push_cast at h'
    linarith
  have sec := enclosure 4 r s lo hi [a,b,c,d,e] 0
  have slab := enclosure 5 r s lo hi [a,b,c,d,e] 0
  simp only [List.map_cons, List.map_nil, Int.cast_zero, zero_sub] at sec slab
  let p : ℝ := 16*a*b*c*d*e
  have hp : 0 < p := by unfold p; positivity
  have lower : 0 ≤ (bound 4 r [a,b,c,d,e] 0 false : ℝ) := by
    have bad := fun (neg : (bound 4 r [a,b,c,d,e] 0 false : ℝ) < 0) =>
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) r) neg.le
    by_contra! neg
    specialize bad neg
    cases diag <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at ok
    · have h₁ := Int.cast_lt (R := ℝ) |>.mpr ok.1.1.1
      push_cast at h₁
      unfold p at hp
      linarith only [bad,hp,h₁]
    · have h₁ := Int.cast_lt (R := ℝ) |>.mpr ok.1
      push_cast at h₁
      unfold p at hp
      linarith only [bad,hp,h₁]
  have mlo := mul_le_mul lo sec.1 lower (by positivity)
  have mhi := mul_le_mul hi sec.2 (lower.trans sec.1) (by positivity)
  simp only [sectionValue, slabValue]
  unfold s at mlo mhi slab
  generalize signed 4 _ _ = F at mlo mhi ⊢
  generalize signed 5 _ _ = G at slab ⊢
  cases diag <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at ok ⊢
  · obtain ⟨⟨⟨s₁,s₂⟩,w₁⟩,w₂⟩ := ok
    have sl := Int.cast_lt (R := ℝ) |>.mpr s₁
    have su := Int.cast_lt (R := ℝ) |>.mpr s₂
    have wl := Int.cast_lt (R := ℝ) |>.mpr w₁
    have wu := Int.cast_lt (R := ℝ) |>.mpr w₂
    push_cast at sl su wl wu
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp
    · linarith only [sl,mlo]
    · linarith only [su,mhi]
    · linarith only [wu,slab.2]
    · linarith only [wl,slab.1]
  · have sl := Int.cast_lt (R := ℝ) |>.mpr ok.1
    have wu := Int.cast_lt (R := ℝ) |>.mpr ok.2
    push_cast at sl wu
    constructor <;> field_simp
    · linarith only [sl,mlo]
    · linarith only [wu,slab.2]

#print axioms test_sound
end
end Cube4Maximum.Grid
