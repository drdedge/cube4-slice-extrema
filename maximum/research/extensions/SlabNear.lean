import SlabMin
import SlabInt

namespace Cube4Maximum
open intervalIntegral
set_option maxHeartbeats 1200000

private theorem ramp_integral (r t : ℝ) (ht : 0 ≤ t) :
    (∫ x in -t..t, ramp 1 (r+x)) = (ramp 2 (r+t) - ramp 2 (r-t))/2 := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  · have e := integrate_ramp 1 (by decide) t r h
    rw [integral_comp_mul_left (fun x => ramp 1 (r+x)) h.ne',
      smul_eq_mul, mul_neg, mul_one] at e
    simp only [Nat.cast_one] at e
    field_simp at e
    linarith

private theorem width_integral (a b r t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (l₁ : a-b ≤ t-r) (l₂ : a-b ≤ t+r) (u₁ : t-r ≤ a+b) (u₂ : t+r ≤ a+b)
    (hab : b ≤ a) :
    (∫ s in -t..t, width a b (-s+r)) = 4*a-((a+b-t)^2+r^2)/b := by
  have hw (s : ℝ) : width a b (s+r) =
      (ramp 1 (a+r+b+s) - ramp 1 (a+r-b+s) -
       ramp 1 (-a+r+b+s) + ramp 1 (-a+r-b+s))/b := by
    rw [width_eq _ _ _ ha hb]
    simp only [ramp,pow_one]
    ring_nf
  rw [integral_comp_neg (fun s => width a b (s+r)), neg_neg]
  have ht : 0 ≤ t := by linarith
  simp (disch := apply Continuous.intervalIntegrable; unfold ramp; fun_prop) only
    [hw,integral_div,integral_sub,integral_add,ramp_integral _ _ ht]
  unfold ramp
  repeat' first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  field_simp
  ring

private theorem quadratic_mean (A B C r c : ℝ) :
    (∫ y in (-1:ℝ)..1, A - (B + (r+c*y)^2)/C) =
      2*(A - (B+c^2/3+r^2)/C) := by
  let F := fun y => A*y - (B*y+r^2*y+r*c*y^2+c^2*y^3/3)/C
  have h (y : ℝ) : HasDerivAt F (A - (B+(r+c*y)^2)/C) y := by
    unfold F
    convert (((hasDerivAt_id' y).const_mul A).sub
      ((((((hasDerivAt_id' y).const_mul B).add ((hasDerivAt_id' y).const_mul (r^2))).add
        (((hasDerivAt_id' y).pow 2).const_mul (r*c))).add
        ((((hasDerivAt_id' y).pow 3).const_mul (c^2)).div_const 3)).div_const C)) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => h y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  ring

variable (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
  (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1)
include hab hbc hcd hd hn

private theorem slab_sorted :
    slabAt ![a,b,c,d] t = ∫ s in (0:ℝ)..t, graphAt a b c d s := by
  have hx : unitNormal ![a,b,c,d] := by
    rw [unitNormal, Fin.sum_univ_four]
    exact hn
  unfold slabAt
  apply integral_congr
  intro s _
  rw [volumeAt_graph _ _ hx, mag_of_sorted _ hab hbc hcd hd]
  rfl

theorem slab_plateau (ht : 0 ≤ t) (hu : t ≤ a-b-c-d) :
    slabAt ![a,b,c,d] t = t/a := by
  have ha : 0 < a := by
    by_contra! h
    simp [show a = 0 by linarith,show b = 0 by linarith,
      show c = 0 by linarith,show d = 0 by linarith] at hn
  rw [slab_sorted a b c d t hab hbc hcd hd hn]
  calc
    _ = ∫ _s in (0:ℝ)..t, (∫ _z in (-1:ℝ)..1, ∫ _y in (-1:ℝ)..1,
          ∫ _x in (-1:ℝ)..1, (1:ℝ))/(8*a) := by
      apply integral_congr
      intro s hs
      unfold graphAt width
      congr 1
      apply integral_congr
      intro z hz
      apply integral_congr
      intro y hy
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht] at hs
      rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx hy hz
      apply ite_eq_left
      rw [abs_le]
      have bound (w u : ℝ) (hw : 0 ≤ w) (hu : u ∈ Set.Icc (-1:ℝ) 1) :
          -w ≤ w*u ∧ w*u ≤ w := by constructor <;> nlinarith [hu.1,hu.2]
      constructor <;> linarith [hs.1,hs.2,bound b x (by linarith) hx,
        bound c y (by linarith) hy,bound d z hd hz]
    _ = _ := by simp only [integral_const,smul_eq_mul]; field_simp; ring

/-- Both shifted thresholds lie on the sloping sides of the two-coordinate density. -/
theorem slab_chamber (hb : 0 < b) (hl : a-b+c+d ≤ t) (hu : t ≤ a+b-c-d) :
    slabAt ![a,b,c,d] t = 1 - ((a+b-t)^2 + (c^2+d^2)/3)/(4*a*b) := by
  have ha := hb.trans_le hab
  rw [slab_sorted a b c d t hab hbc hcd hd hn, graphAt_integral a b c d t ha hb]
  have e : (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, ∫ s in -t..t,
      width a b (-s + d*z + c*y)) =
      ∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, 4*a-((a+b-t)^2+(d*z+c*y)^2)/b := by
    apply integral_congr
    intro z hz
    apply integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy hz
    simp only [add_assoc (-_ : ℝ)]
    apply width_integral a b _ t ha hb _ _ _ _ hab <;>
      nlinarith [hy.1,hy.2,hz.1,hz.2,show 0 ≤ c by linarith]
  have outer := quadratic_mean (4*a) ((a+b-t)^2+c^2/3) b 0 d
  simp only [zero_add] at outer
  rw [e]
  simp only [quadratic_mean,integral_const_mul,outer]
  field_simp
  ring

/-- A sum of two nonnegative errors when the squared offset exceeds two thirds. -/
theorem slab_pair_gap (hb : 0 < b) (hl : a-b+c+d ≤ t) (hu : t ≤ a+b-c-d) :
    4*a*b*((1+t^2)/2-slabAt ![a,b,c,d] t) =
      ((a+b)*t-1)^2+(c^2+d^2)*(t^2-2/3) := by
  have ha := hb.trans_le hab
  rw [slab_chamber a b c d t hab hbc hcd hd hn hb hl hu]
  field_simp
  ring_nf
  nlinarith [congrArg (fun x => x*t^2) hn]

theorem slab_pair_bound (hb : 0 < b) (hl : a-b+c+d ≤ t) (hu : t ≤ a+b-c-d)
    (ht : 2/3 < t^2) :
    slabAt ![a,b,c,d] t ≤ (1+t^2)/2 ∧
    (slabAt ![a,b,c,d] t = (1+t^2)/2 ↔ c = 0 ∧ d = 0 ∧ (a+b)*t = 1) := by
  have ha := hb.trans_le hab
  have h := slab_pair_gap a b c d t hab hbc hcd hd hn hb hl hu
  have hp : 0 < 4*a*b := by positivity
  have hq := sub_pos.mpr ht
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hp
    rw [h]
    positivity
  · rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_left hp.ne', h, add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)]
    simp only [sq_eq_zero_iff, sub_eq_zero, mul_eq_zero, hq.ne', or_false,
      add_eq_zero_iff_of_nonneg (sq_nonneg c) (sq_nonneg d)]
    tauto

#print axioms slab_plateau
#print axioms slab_pair_bound
end Cube4Maximum
