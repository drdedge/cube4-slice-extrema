import Signs
namespace Cube4Maximum.Subdivision
open Lean.Grind Field.NormNum
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [IsCharP R 0]
def liftPt (v : Point Rat) : Point R := fun i => ofRat (v i)

theorem lift_wall (s v : Point Rat) :
    wall (liftPt s) (liftPt v) = (ofRat (wall s v) : R) := by
  simp only [wall,liftPt,ofRat_add,ofRat_mul,ofRat_sub]

theorem lift_num (ss : List (Point Rat)) (a b c d : Point Rat) :
    num (ss.map liftPt) (liftPt a) (liftPt b) (liftPt c) (liftPt d) =
      (ofRat (num ss a b c d) : R) := by
  induction ss with
  | nil => simp only [List.map_nil,num]; exact ofNat_eq 0
  | cons s ss ih =>
    simp only [List.map_cons,num,ih,term,lift_wall,ofRat_add,ofRat_mul,liftPt]

theorem lift_raw (ss : List (Point Rat)) (a b c d : Point Rat) :
    raw (ss.map liftPt) (.lower 0) (liftPt a) (liftPt b) (liftPt c) (liftPt d) =
      (ofRat (raw ss (.lower 0) a b c d) : R) := by
  simp only [raw,base,lift_num,ofRat_add,ofRat_mul,ofRat_sub,ofRat_neg,
    Semiring.zero_mul,liftPt]
  rw [ofNat_eq 48,ofNat_eq 27,ofNat_eq 120778,ofNat_eq 0,ofNat_eq 10000000]
  rfl

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

omit [IsCharP R 0] in
theorem lift_nonneg (x : Rat) (hx : 0 ≤ x) : (0 : R) ≤ ofRat x := by
  have hp : (0 : R) < (NatCast.natCast x.den : R) := OrderedRing.pos_natCast_of_pos _ x.den_pos
  have hn : (0 : R) ≤ (IntCast.intCast x.num : R) := OrderedRing.nonneg_intCast_of_nonneg _ (Rat.num_nonneg.mpr hx)
  unfold ofRat
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg hn (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))

variable [DecidableLE R] [DecidableLT R]

omit [DecidableLE R] [DecidableLT R] in
theorem lift_le {x y : Rat} (h : x ≤ y) : (ofRat x : R) ≤ ofRat y := by
  have ht : (0:R) ≤ ofRat (y-x) := lift_nonneg _ (by grind)
  rw [ofRat_sub] at ht
  grind

omit [DecidableLT R] in
theorem lift_signs (vs ss : List (Point Rat)) (active : Bool) (h : raySigns vs ss active = true) :
    raySigns (vs.map (liftPt (R:=R))) (ss.map liftPt) active = true := by
  have h0 : (0:R) = ofRat 0 := ofNat_eq 0
  simp only [raySigns,List.all_eq_true,List.mem_map] at h ⊢
  rintro _ ⟨s,hs,rfl⟩ _ ⟨v,hv,rfl⟩
  have he := h s hs v hv
  rw [lift_wall,h0]
  cases active <;> simp at he ⊢ <;> exact lift_le he

theorem lift_ok (vs ss : List (Point Rat))
    (h : verify (forms ss) (.leaf (.lower 0)) vs = true) :
    verify (forms (ss.map liftPt)) (.leaf (.lower 0)) (vs.map (liftPt (R:=R))) = true := by
  simp only [verify,List.all_eq_true,strictTest,Bool.not_false,Bool.true_or,
    Bool.and_true,decide_eq_true_eq,List.mem_map] at h ⊢
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩
  have ht : (0:R) ≤ ofRat (forms ss (.lower 0) a b c d) :=
    lift_nonneg _ (h a ha b hb c hc d hd)
  simp only [forms,symm4,triple,pair,ofRat_add] at ht
  simp only [forms,symm4,triple,pair,lift_raw]
  exact ht
end Cube4Maximum.Subdivision
