import Integer

namespace Cube4Maximum.Subdivision
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

def intSigns (vs ss : List Ray) (b : Bool) :=
  ss.all fun s => vs.all fun v => if b then decide (0 ≤ wall s v) else decide (wall s v ≤ 0)

theorem raySignsI (vs ss : List Ray) (b : Bool) (h : intSigns vs ss b = true) :
    raySigns (vs.map (liftI (R := R))) (ss.map liftI) b = true := by
  simp only [intSigns,raySigns,List.all_eq_true] at h ⊢
  intro s hs v hv
  obtain ⟨s,hs0,rfl⟩ := List.mem_map.mp hs
  obtain ⟨v,hv0,rfl⟩ := List.mem_map.mp hv
  specialize h s hs0 v hv0
  rw [wallI]
  cases b <;> simp at h ⊢
  · have hn := OrderedRing.nonneg_intCast_of_nonneg (R := R) (-(wall s v)) (by omega)
    rw [Ring.intCast_neg] at hn
    grind
  · exact OrderedRing.nonneg_intCast_of_nonneg _ h

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem total_filter (f : Ray → Bool) (ss : List Ray) (x : Point R) :
    total (ss.map liftI) x = total ((ss.filter f).map liftI) x +
      total ((ss.filter fun s => !(f s)).map liftI) x := by
  induction ss with
  | nil => simp only [List.filter_nil,List.map_nil,total]; grind
  | cons s ss ih =>
    cases h : f s <;> simp [h,total,ih] <;> grind

def litRay (vs : List Ray) (s : Ray) := vs.any fun v => decide (0 < wall s v)

theorem wallTotal (vs ss : List Ray)
    (ha : intSigns vs (ss.filter (litRay vs)) true = true)
    (hb : intSigns vs (ss.filter fun s => !(litRay vs s)) false = true)
    (x : Point R) (hx : InCone (vs.map liftI) x) (hn : x ≠ zero) :
    total (ss.map liftI) x = num ((ss.filter (litRay vs)).map liftI) x x x x := by
  rw [total_filter (litRay vs),active_num _ _ x hx hn (raySignsI _ _ _ ha),
    inactive_num _ _ x hx hn (raySignsI _ _ _ hb),Semiring.add_zero]


def allSigns : List Ray := [
  (row 1 1 1 1 0),
  (row 1 1 1 (-1) 0),
  (row 1 1 (-1) 1 0),
  (row 1 1 (-1) (-1) 0),
  (row 1 (-1) 1 1 0),
  (row 1 (-1) 1 (-1) 0),
  (row 1 (-1) (-1) 1 0),
  (row 1 (-1) (-1) (-1) 0),
  (row (-1) 1 1 1 0),
  (row (-1) 1 1 (-1) 0),
  (row (-1) 1 (-1) 1 0),
  (row (-1) 1 (-1) (-1) 0),
  (row (-1) (-1) 1 1 0),
  (row (-1) (-1) 1 (-1) 0),
  (row (-1) (-1) (-1) 1 0),
  (row (-1) (-1) (-1) (-1) 0)]

-- Roots in cover.json order. Reduction also checks the active list.
set_option maxHeartbeats 4000000

theorem wallRoot0 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 0),(row 1 1 0 0 0),(row 2 1 1 0 0),(row 3 1 1 1 0),(row 1 0 0 0 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0),(row 1 (-1) (-1) 1 0),(row 1 (-1) (-1) (-1) 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot1 (x : Point R)
    (hx : InCone ([(row 3 1 1 1 0),(row 1 1 0 0 0),(row 2 1 1 0 0),(row 1 1 1 1 0),(row 2 1 1 1 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0),(row 1 (-1) (-1) 1 0),(row (-1) 1 1 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot2 (x : Point R)
    (hx : InCone ([(row 3 1 1 1 0),(row 1 1 0 0 0),(row 2 1 1 0 0),(row 2 1 1 1 1),(row 1 0 0 0 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0),(row 1 (-1) (-1) 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot3 (x : Point R)
    (hx : InCone ([(row 2 1 1 0 0),(row 1 1 0 0 0),(row 1 1 1 0 0),(row 1 1 1 1 0),(row 3 2 2 0 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0),(row (-1) 1 1 1 0),(row (-1) 1 1 (-1) 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot4 (x : Point R)
    (hx : InCone ([(row 2 1 1 0 0),(row 1 1 0 0 0),(row 3 2 2 0 1),(row 1 1 1 1 0),(row 2 1 1 1 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0),(row (-1) 1 1 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot5 (x : Point R)
    (hx : InCone ([(row 2 1 1 0 0),(row 1 1 0 0 0),(row 3 2 2 0 1),(row 2 1 1 1 1),(row 1 0 0 0 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot6 (x : Point R)
    (hx : InCone ([(row 3 2 2 0 1),(row 1 1 0 0 0),(row 1 1 1 0 0),(row 1 1 1 1 0),(row 1 1 1 0 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0),(row (-1) 1 1 1 0),(row (-1) 1 1 (-1) 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot7 (x : Point R)
    (hx : InCone ([(row 2 1 1 1 1),(row 1 1 0 0 0),(row 3 2 2 0 1),(row 1 1 1 1 0),(row 1 1 1 0 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0),(row (-1) 1 1 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot8 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 0),(row 3 2 2 0 1),(row 2 1 1 1 1),(row 1 1 1 0 1)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row 1 (-1) 1 (-1) 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot9 (x : Point R)
    (hx : InCone ([(row 2 1 1 1 1),(row 1 1 0 0 0),(row 1 1 1 0 1),(row 1 1 1 1 0),(row 2 2 1 1 2)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0),(row (-1) 1 1 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot10 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 0),(row 1 1 1 0 1),(row 2 1 1 1 1),(row 2 2 1 1 2)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0),(row 1 (-1) 1 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot11 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 0),(row 1 1 1 0 1),(row 2 2 1 1 2),(row 1 1 0 0 2)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 1 (-1) (-1) 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot12 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 1),(row 2 2 1 1 2),(row 1 1 1 0 1),(row 2 1 1 1 1),(row 1 1 1 1 2)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0),(row 1 (-1) 1 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot13 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 2),(row 1 1 1 0 1),(row 2 2 1 1 2),(row 1 1 1 1 2)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0),(row 1 1 (-1) 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot14 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 2),(row 1 1 1 0 1),(row 1 1 1 1 2),(row 1 1 1 0 3)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0),(row 1 1 1 (-1) 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

theorem wallRoot15 (x : Point R)
    (hx : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 2),(row 1 1 1 0 3),(row 1 1 1 1 2),(row 1 1 1 1 4)].map liftI) x)
    (hn : x ≠ zero) :
    total (allSigns.map liftI) x =
      num ([(row 1 1 1 1 0)].map liftI) x x x x := by
  exact wallTotal _ allSigns (by decide +kernel) (by decide +kernel) x hx hn

#print axioms wallRoot15
end Cube4Maximum.Subdivision
