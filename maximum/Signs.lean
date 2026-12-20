import Quartic
namespace Cube4Maximum.Subdivision
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

def cuts (s x : Point R) : R := if 0 ≤ wall s x then term s x x x x else 0
def total : List (Point R) → Point R → R
  | [], _ => 0
  | s::ss, x => cuts s x + total ss x

def raySigns (vs ss : List (Point R)) (active : Bool) : Bool :=
  ss.all fun s => vs.all fun v => if active then decide (0 ≤ wall s v) else decide (wall s v ≤ 0)

theorem active_num (vs ss : List (Point R)) (x : Point R) (hx : InCone vs x)
    (hn : x ≠ zero) (hs : raySigns vs ss true = true) :
    total ss x = num ss x x x x := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [raySigns,List.all_cons,Bool.and_eq_true,ite_true] at hs
    have h : 0 ≤ wall s x := by
      have hl : Linear (wall s) := by simp only [Linear,wall,add,scale,zero]; grind
      apply (extend (wall s) hl false vs _ x hx hn).1
      intro v hv
      exact ⟨of_decide_eq_true (List.all_eq_true.mp hs.1 v hv), by simp⟩
    simp only [total,cuts,ite_eq_left h,num,ih hs.2]

theorem inactive_num (vs ss : List (Point R)) (x : Point R) (hx : InCone vs x)
    (hn : x ≠ zero) (hs : raySigns vs ss false = true) : total ss x = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [raySigns,List.all_cons,Bool.and_eq_true,Bool.false_eq_true,ite_false] at hs
    have h : 0 ≤ -wall s x := by
      have hl : Linear (fun v => -wall s v) := by simp only [Linear,wall,add,scale,zero]; grind
      apply (extend _ hl false vs _ x hx hn).1
      intro v hv
      have he : wall s v ≤ 0 := of_decide_eq_true (List.all_eq_true.mp hs.1 v hv)
      exact ⟨by grind,by simp⟩
    simp only [total,cuts,ih hs.2,term]
    split <;> grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem total_append (a b : List (Point R)) (x : Point R) :
    total (a ++ b) x = total a x + total b x := by
  induction a with
  | nil => simp only [List.nil_append,total]; grind
  | cons s a ih => simp only [List.cons_append,total,ih]; grind

variable [DecidableLT R]

theorem local_bound (vs a b : List (Point R)) (tree : Tree R)
    (ok : verify (forms a) tree vs = true)
    (ha : raySigns vs a true = true) (hb : raySigns vs b false = true)
    (x : Point R) (hx : InCone vs x) (hn : x ≠ zero) (eq : H x x = 0) :
    10000000 * total (a ++ b) x ≤ 48*27*120778*x 0*x 1*x 2*x 3 := by
  rw [total_append, active_num vs a x hx hn ha,inactive_num vs b x hx hn hb]
  have h := cube_bound a tree vs ok x hx hn eq
  grind

#print axioms local_bound
end Cube4Maximum.Subdivision
