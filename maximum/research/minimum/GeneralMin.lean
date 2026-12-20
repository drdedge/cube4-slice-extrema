import Integer
namespace Cube4Maximum.Subdivision
open Lean.Grind
set_option maxHeartbeats 4000000
attribute [local instance] Semiring.natCast Ring.intCast

def minH {R : Type} [CommRing R] (p : R) (a b : Point R) :=
  10000000000*a 4*b 4 - p*(a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3)

def minRaw {R : Type} [CommRing R] (p : R) (ss : List (Point R)) (k : R) (M : Mat R) : Polar R :=
  fun a b c d => k * (100000000*num ss a b c d - 48*41421357*a 0*b 1*c 2*d 3) +
    minH p a b * bil M c d

variable {R : Type} [Field R]
theorem ml_minCorr (p : R) (M : Mat R) :
    Multilinear (fun a b c d => minH p a b * bil M c d) := by
  have h1 (y : Point R) : Linear (fun x => bil M x y) := by
    simp only [Linear,bil,dot5,zero,scale,add]
    grind
  have h2 (x : Point R) : Linear (bil M x) := by
    simp only [Linear,bil,dot5,zero,scale,add]
    grind
  intro a b c
  refine ⟨?_,?_,(h1 c).times (minH p a b),(h2 c).times (minH p a b)⟩
  all_goals simp only [Linear,minH,zero,scale,add] <;> grind


theorem ml_minRaw (p : R) (ss : List (Point R)) (k : R) (M : Mat R) :
    Multilinear (minRaw p ss k M) := by
  have hp : Multilinear (fun a b c d : Point R => -(48*41421357*a 0*b 1*c 2*d 3)) := by
    intro a b c
    simp only [Linear,zero,add,scale]
    grind
  have e : minRaw p ss k M = fun a b c d =>
      k * (100000000*num ss a b c d + -(48*41421357*a 0*b 1*c 2*d 3)) +
      minH p a b * bil M c d := by
    funext a b c d
    unfold minRaw
    grind
  rw [e]
  intro a b c
  obtain ⟨a0,b0,c0,d0⟩ := ml_num ss a b c
  obtain ⟨a1,b1,c1,d1⟩ := hp a b c
  obtain ⟨a2,b2,c2,d2⟩ := ml_minCorr p M a b c
  exact ⟨(((a0.times _).plus a1).times k).plus a2,(((b0.times _).plus b1).times k).plus b2,
    (((c0.times _).plus c1).times k).plus c2,(((d0.times _).plus d1).times k).plus d2⟩

theorem minRawI (p : Int) (ss : List Ray) (k : Int) (M : Mat Int) (a b c d : Ray) :
    minRaw (p:R) (ss.map liftI) (k : R) (liftM M) (liftI a) (liftI b) (liftI c) (liftI d) =
      (IntCast.intCast (minRaw p ss k M a b c d) : R) := by
  simp only [minRaw,numI,minH,bil,dot5,liftM,liftI,Ring.intCast_add,
    Ring.intCast_mul,Ring.intCast_sub]
  grind

def minTest (p : Int) (vs ss : List Ray) (k : Int) (M : Mat Int) :=
  decide (0 ≤ k) && four (fun a b c d =>
    if k == 0 then decide (0 < symm4 (minRaw p ss k M) a b c d)
    else decide (0 ≤ symm4 (minRaw p ss k M) a b c d)) vs

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem minTestSound (p : Int) (vs ss : List Ray) (k : Int) (M : Mat Int) (ht : minTest p vs ss k M = true)
    (x : Point R) (hx : InCone (vs.map liftI) x) (hn : x ≠ zero) :
    Sign (k == 0) (symm4 (minRaw (p:R) (ss.map liftI) (k : R) (liftM M)) x x x x) := by
  have h := Bool.and_eq_true _ _ |>.mp ht
  let chk := fun z : Int => if k == 0 then decide (0 < z) else decide (0 ≤ z)
  have hs := symm_all (minRaw p ss k M) chk vs h.2
  have hh : Sign (k == 0) (symm4 (minRaw (p:R) (ss.map liftI) (k : R) (liftM M)) x x x x) := by
    apply polar_sound _ (ml_symm (ml_minRaw _ _ _ _)) _ _ _ x hx hn
    simp only [List.mem_map]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩
    have hx' := hs a ha b hb c hc d hd
    have hcast : symm4 (minRaw (p:R) (ss.map liftI) (k : R) (liftM M)) (liftI a) (liftI b) (liftI c) (liftI d) =
        (IntCast.intCast (symm4 (minRaw p ss k M) a b c d) : R) := by
      simp only [symm4,triple,pair,minRawI,Ring.intCast_add]
    rw [hcast]
    unfold chk at hx'
    split at hx' <;> rename_i hcond
    · have hp : (0:R) < (IntCast.intCast (symm4 (minRaw p ss k M) a b c d) : R) :=
        OrderedRing.pos_intCast_of_pos _ (of_decide_eq_true hx')
      exact ⟨by grind,fun _ => hp⟩
    exact ⟨OrderedRing.nonneg_intCast_of_nonneg _ (of_decide_eq_true hx'),by grind⟩

  exact hh

def minTests (v s : List Ray) (k : Int) (M : Mat Int) :=
  minTest 1715728752 v s k M && minTest 1715728754 v s k M

def minFeasible (x : Point R) :=
  0 ≤ minH 1715728752 x x ∧ minH 1715728754 x x ≤ 0

theorem minTested (v s : List Ray) (k : Int) (M : Mat Int) (ok : minTests v s k M = true)
    (x : Point R) (hx : InCone (v.map liftI) x) (hn : x ≠ zero) (he : minFeasible x) :
    48*41421357*x 0*x 1*x 2*x 3 ≤ 100000000*num (s.map liftI) x x x x := by
  obtain ⟨hl,hh⟩ := (Bool.and_eq_true _ _).mp ok
  have hk : 0 ≤ k := of_decide_eq_true ((Bool.and_eq_true _ _).mp hl).1
  have l := minTestSound _ v s k M hl x hx hn
  have h := minTestSound _ v s k M hh x hx hn
  rw [diag] at l h
  unfold minRaw at l h
  have c1 : ((1715728752:Int) : R) = 1715728752 := by grind
  have c2 : ((1715728754:Int) : R) = 1715728754 := by grind
  rw [c1] at l
  rw [c2] at h
  have sign : Sign (k == 0) (24 * ((k:R) *
      (100000000*num (s.map liftI) x x x x - 48*41421357*x 0*x 1*x 2*x 3))) := by
    by_cases hm : 0 ≤ bil (liftM M) x x
    · have := OrderedRing.mul_nonneg (show 0 ≤ -minH 1715728754 x x by have := he.2; grind) hm
      exact ⟨by have := h.1; grind, fun e => by have := h.2 e; grind⟩
    · have := OrderedRing.mul_nonneg he.1 (show 0 ≤ -bil (liftM M) x x by grind)
      exact ⟨by have := l.1; grind, fun e => by have := l.2 e; grind⟩
  by_cases hz : k = 0
  · subst k
    have hp := sign.2 rfl
    rw [Ring.intCast_zero] at hp
    grind
  have hp : (0:R) < (k:R) := OrderedRing.pos_intCast_of_pos _ (by omega)
  apply Classical.byContradiction
  intro hb
  have hm := OrderedRing.mul_pos hp
    (show 0 < 48*41421357*x 0*x 1*x 2*x 3 - 100000000*num (s.map liftI) x x x x by grind)
  have := sign.1
  grind

#print axioms minTested
end Cube4Maximum.Subdivision
