import Grid

namespace Cube4Maximum.Grid

private def tailFrom (k : Nat) := List.range' k (21 - k)

private theorem mem_tailFrom {k n : Nat} (lo : k ≤ n) (hi : n ≤ 20) :
    n ∈ tailFrom k := by
  apply List.mem_range'.mpr
  exact ⟨n-k, by omega, by simp; omega⟩

private def triples (b : Nat) :=
  (tailFrom b).flatMap fun c =>
    (tailFrom c).flatMap fun d =>
      (tailFrom d).map fun e => (c,d,e)

/-- Consume exactly one square-root witness per ordered suffix. -/
private def check (a b : Nat) : List (Nat × Nat × Nat) → List Nat → Bool
  | [], [] => true
  | (c,d,e) :: ts, r :: rs => test a b c d e r (a == e) && check a b ts rs
  | _, _ => false

def batch (a b : Nat) := check a b (triples b)

private theorem check_sound {a b : Nat} {ts : List (Nat × Nat × Nat)} {rs : List Nat}
    (ok : check a b ts rs = true) {c d e : Nat} (h : (c,d,e) ∈ ts) :
    ∃ r, test a b c d e r (a == e) = true := by
  induction ts generalizing rs with
  | nil => simp at h
  | cons t ts ih =>
    obtain ⟨i,j,k⟩ := t
    cases rs with
    | nil => simp [check] at ok
    | cons r rs =>
      simp only [check, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact ⟨r,ok.1⟩
      · exact ih ok.2 h

theorem batch_sound {a b c d e : Nat} (ok : ∃ rs, batch a b rs = true)
    (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (hi : e ≤ 20) :
    ∃ r, test a b c d e r (a == e) = true := by
  obtain ⟨rs,h⟩ := ok
  apply check_sound h
  exact List.mem_flatMap.mpr ⟨c,mem_tailFrom bc (by omega),
    List.mem_flatMap.mpr ⟨d,mem_tailFrom cd (by omega),
      List.mem_map.mpr ⟨e,mem_tailFrom de hi,rfl⟩⟩⟩

end Cube4Maximum.Grid
