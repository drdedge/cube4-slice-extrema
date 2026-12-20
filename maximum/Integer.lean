import Signs
import Unordered

namespace Cube4Maximum.Subdivision
open Lean.Grind
set_option maxHeartbeats 4000000
attribute [local instance] Semiring.natCast Ring.intCast
abbrev Mat (R : Type) := Fin 5 → Point R
abbrev Ray := Point Int
def row {R : Type} (a b c d t : R) : Point R := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => t

def dot5 {R : Type} [CommRing R] (u v : Point R) :=
  u 0*v 0 + u 1*v 1 + u 2*v 2 + u 3*v 3 + u 4*v 4

def bil {R : Type} [CommRing R] (M : Mat R) (x y : Point R) :=
  dot5 x (fun i => dot5 (M i) y)

def rawLP {R : Type} [CommRing R] (ss : List (Point R)) (k : R) (M : Mat R) : Polar R :=
  fun a b c d => k * (48*27*120778*a 0*b 1*c 2*d 3 - 10000000*num ss a b c d) +
    H a b * bil M c d

variable {R : Type} [Field R]
theorem ml_corr (M : Mat R) :
    Multilinear (fun a b c d => H a b * bil M c d) := by
  have h1 (y : Point R) : Linear (fun x => bil M x y) := by
    simp only [Linear,bil,dot5,zero,scale,add]
    grind
  have h2 (x : Point R) : Linear (bil M x) := by
    simp only [Linear,bil,dot5,zero,scale,add]
    grind
  intro a b c
  refine ⟨?_,?_,(h1 c).times (H a b),(h2 c).times (H a b)⟩
  all_goals simp only [Linear,H,zero,scale,add] <;> grind

theorem ml_rawLP (ss : List (Point R)) (k : R) (M : Mat R) :
    Multilinear (rawLP ss k M) := by
  have hp : Multilinear (raw ss (.lower 0)) := by
    intro a b c
    obtain ⟨u,v,w,z⟩ := ml_base (.lower 0) a b c
    obtain ⟨i,j,l,m⟩ := ml_num ss a b c
    exact ⟨u.plus (i.times _),v.plus (j.times _),w.plus (l.times _),z.plus (m.times _)⟩
  have e : rawLP ss k M = fun a b c d => k * raw ss (.lower 0) a b c d +
      H a b * bil M c d := by
    funext a b c d
    simp only [rawLP,raw,base]
    grind
  rw [e]
  intro a b c
  obtain ⟨a1,b1,c1,d1⟩ := hp a b c
  obtain ⟨a2,b2,c2,d2⟩ := ml_corr M a b c
  exact ⟨(a1.times k).plus a2,(b1.times k).plus b2,
    (c1.times k).plus c2,(d1.times k).plus d2⟩

def liftI (v : Ray) : Point R := fun i => (v i : R)
def liftM (M : Mat Int) : Mat R := fun i => liftI (M i)

theorem wallI (s x : Ray) : wall (liftI s) (liftI x) = (IntCast.intCast (wall s x) : R) := by
  simp only [wall,liftI,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_sub]

theorem numI (ss : List Ray) (a b c d : Ray) :
    num (ss.map liftI) (liftI a) (liftI b) (liftI c) (liftI d) =
      (IntCast.intCast (num ss a b c d) : R) := by
  induction ss with
  | nil => simp only [List.map_nil,num,Ring.intCast_zero]
  | cons s ss ih =>
    simp only [List.map_cons,num,ih,term,wallI,Ring.intCast_add,Ring.intCast_mul,liftI]

theorem rawI (ss : List Ray) (k : Int) (M : Mat Int) (a b c d : Ray) :
    rawLP (ss.map liftI) (k : R) (liftM M) (liftI a) (liftI b) (liftI c) (liftI d) =
      (IntCast.intCast (rawLP ss k M a b c d) : R) := by
  simp only [rawLP,numI,H,bil,dot5,liftM,liftI,Ring.intCast_add,
    Ring.intCast_mul,Ring.intCast_sub]
  grind

def tests (vs ss : List Ray) (k : Int) (M : Mat Int) :=
  decide (0 ≤ k) && four (fun a b c d =>
    if k == 0 then decide (0 < symm4 (rawLP ss k M) a b c d)
    else decide (0 ≤ symm4 (rawLP ss k M) a b c d)) vs

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem tested (vs ss : List Ray) (k : Int) (M : Mat Int) (ht : tests vs ss k M = true)
    (x : Point R) (hx : InCone (vs.map liftI) x) (hn : x ≠ zero) (he : H x x = 0) :
    10000000*num (ss.map liftI) x x x x ≤ 48*27*120778*x 0*x 1*x 2*x 3 := by
  have h := Bool.and_eq_true _ _ |>.mp ht
  let chk := fun z : Int => if k == 0 then decide (0 < z) else decide (0 ≤ z)
  have hs := symm_all (rawLP ss k M) chk vs h.2
  have hh : Sign (k == 0) (symm4 (rawLP (ss.map liftI) (k : R) (liftM M)) x x x x) := by
    apply polar_sound _ (ml_symm (ml_rawLP _ _ _)) _ _ _ x hx hn
    simp only [List.mem_map]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩
    have hx' := hs a ha b hb c hc d hd
    have hcast : symm4 (rawLP (ss.map liftI) (k : R) (liftM M)) (liftI a) (liftI b) (liftI c) (liftI d) =
        (IntCast.intCast (symm4 (rawLP ss k M) a b c d) : R) := by
      simp only [symm4,triple,pair,rawI,Ring.intCast_add]
    rw [hcast]
    unfold chk at hx'
    split at hx' <;> rename_i hcond
    · have hp : (0:R) < (IntCast.intCast (symm4 (rawLP ss k M) a b c d) : R) :=
        OrderedRing.pos_intCast_of_pos _ (of_decide_eq_true hx')
      exact ⟨by grind,fun _ => hp⟩
    exact ⟨OrderedRing.nonneg_intCast_of_nonneg _ (of_decide_eq_true hx'),by grind⟩
  rw [diag] at hh
  simp only [rawLP,he] at hh
  have hk : 0 ≤ k := of_decide_eq_true h.1
  by_cases hz : k = 0
  · subst k
    have hp := hh.2 rfl
    rw [Ring.intCast_zero] at hp
    grind
  have hp : (0:R) < (k:R) := OrderedRing.pos_intCast_of_pos _ (by omega)
  apply Classical.byContradiction
  intro hb
  have hm := OrderedRing.mul_pos hp
    (show 0 < 10000000*num (ss.map liftI) x x x x - 48*27*120778*x 0*x 1*x 2*x 3 by grind)
  have := hh.1
  grind

#print axioms tested
end Cube4Maximum.Subdivision
