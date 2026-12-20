import GridBatches
import GridReal
import FiveSlab

namespace Cube4Maximum.Grid

/- Each generated batch certifies one pair of leading coordinates.
   Assemble the triangular array by induction, with no trusted enumeration. -/
private theorem nextRow {P : Nat → Prop} {n : Nat} (atN : P (n+1))
    (prev : ∀ i, 0 < i → i ≤ n → P i) : ∀ i, 0 < i → i ≤ n+1 → P i := by
  intro i lo hi
  rcases Nat.eq_or_lt_of_le hi with h|h
  · rw [h]; exact atN
  · exact prev i lo (Nat.le_of_lt_succ h)

private theorem noRow {P : Nat → Prop} : ∀ i, 0 < i → i ≤ 0 → P i := by
  intro i lo hi
  omega

open Lean in
private def rows (n : Nat) (mk : Nat → MacroM (TSyntax `term)) : MacroM (TSyntax `term) := do
  let mut proof ← `(noRow)
  for i in [1:n+1] do
    proof ← `(nextRow $(← mk i) $proof)
  return proof

open Lean in
local macro "gridProof" : term => rows 20 fun b => rows b fun a => do
  let cert := mkIdent (Name.mkSimple s!"batch{a}_{b}")
  `(Exists.intro _ $cert)

set_option maxHeartbeats 2000000 in
private theorem covered : ∀ b : Nat, 0 < b → b ≤ 20 → ∀ a : Nat, 0 < a → a ≤ b →
    ∃ rs, batch a b rs = true :=
  gridProof

private theorem classified {a b c d e : ℕ} (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (cd : c ≤ d) (de : d ≤ e) (hi : e ≤ 20) :
    if a = e then
      121655/100000 < sectionValue a b c d e ∧ 35039/100000 < slabValue a b c d e
    else
      1 < sectionValue a b c d e ∧ sectionValue a b c d e < 121655/100000 ∧
      27/100 < slabValue a b c d e ∧ slabValue a b c d e < 35039/100000 := by
  have hb := ha.trans_le ab
  have hc := hb.trans_le bc
  have hd := hc.trans_le cd
  obtain ⟨r,ok⟩ := batch_sound (covered b hb (by omega) a ha ab) bc cd de hi
  simpa only [beq_iff_eq] using test_sound a b c d e r _ ha hb hc hd (hd.trans_le de) ok

noncomputable section

/-- Evaluate an offset-dependent quantity on the unit representative of a ray. -/
def onRay (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (a b c d e : ℕ) :=
  let s := length5 a b c d e
  f (a/s) (b/s) (c/s) (d/s) (e/s) (27/100)

private theorem signed_div (q : ℕ) (v : List ℝ) (x s : ℝ) (hs : 0 < s) :
    signed q (v.map (· / s)) (x/s) = signed q v x / s^q := by
  induction v generalizing x with
  | nil =>
    simp only [List.map_nil, signed, ← div_pow, ← max_div_div_right hs.le, zero_div]
  | cons a v ih =>
    simp only [List.map_cons, signed, ← add_div, ← sub_div, ih]

theorem normalised {a b c d e : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    onRay section5 a b c d e = sectionValue a b c d e ∧
    onRay slab5 a b c d e = slabValue a b c d e := by
  dsimp only [onRay, sectionValue, slabValue]
  set s := length5 a b c d e with h
  have hs : 0 < s := by rw [h]; unfold length5; positivity
  have scaled (q : ℕ) :
      signed5 (a/s) (b/s) (c/s) (d/s) (e/s) q (-(27/100)) =
        signed q [a,b,c,d,e] (-(27/100*s)) / s^q := by
    have h := signed_div q [a,b,c,d,e] (-(27/100*s)) s hs
    rw [neg_div, mul_div_cancel_right₀ _ hs.ne'] at h
    exact h
  rw [section5_formula _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity), slab5_formula _ _ _ _ _ _ (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity), scaled, scaled]
  constructor <;> field_simp


theorem ray_unit (a b c d e : ℕ) (ha : 0 < a) :
    let s := length5 a b c d e
    (a/s)^2 + (b/s)^2 + (c/s)^2 + (d/s)^2 + (e/s)^2 = 1 := by
  have hs : 0 < length5 a b c d e := by unfold length5; positivity
  simp only [div_pow, ← add_div]
  apply (div_eq_one_iff_eq (by positivity)).mpr
  exact (Real.sq_sqrt (by positivity)).symm

/-- The two rational cuts separate the entire nonconstant grid from the diagonal. -/
theorem grid_comparison (a b c d e : ℕ) (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (cd : c ≤ d) (de : d ≤ e) (hi : e ≤ 20) (ne : a < e) :
    1 < onRay section5 a b c d e ∧ onRay section5 a b c d e < 121655/100000 ∧
    121655/100000 < onRay section5 1 1 1 1 1 ∧
    27/100 < onRay slab5 a b c d e ∧ onRay slab5 a b c d e < 35039/100000 ∧
    35039/100000 < onRay slab5 1 1 1 1 1 := by
  have hb := ha.trans_le ab
  have hc := hb.trans_le bc
  have hd := hc.trans_le cd
  obtain ⟨s,w⟩ := normalised ha hb hc hd (hd.trans_le de)
  obtain ⟨s₁,w₁⟩ := normalised (a := 1) (b := 1) (c := 1) (d := 1) (e := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  rw [s,w,s₁,w₁]
  have grid := classified ha ab bc cd de hi
  have diag := classified (a := 1) zero_lt_one le_rfl le_rfl le_rfl le_rfl (by decide)
  rw [ite_eq_right ne.ne] at grid
  rw [ite_eq_left rfl] at diag
  obtain ⟨x,y,z,w⟩ := grid
  exact ⟨x,y,diag.1,z,w,diag.2⟩

end

#print axioms grid_comparison

end Cube4Maximum.Grid
