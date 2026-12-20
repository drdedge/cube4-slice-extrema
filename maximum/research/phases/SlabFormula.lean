import FiveFormula

namespace Cube4Maximum
open Subdivision intervalIntegral
noncomputable section
set_option maxHeartbeats 2000000

def Subdivision.slabNum : List (Point ℝ) → Point ℝ → ℝ
  | [], _ => 0
  | s :: ss, x => s 0*s 1*s 2*s 3*ramp 4 (wall s x) + slabNum ss x

private def fourth (a b c d : ℝ) (f : ℝ → ℝ) :=
  diffRamp a (diffRamp b (diffRamp c (diffRamp d f)))

-- A fifth positive coordinate averages graphAt over an arbitrary interval.
private theorem integrate_graph (a b c d u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (huv : u < v) :
    fourth a b c d (ramp 4) (-u) - fourth a b c d (ramp 4) (-v) =
      192*a*b*c*d*(∫ x in u..v, graphAt a b c d x) := by
  have hp : 0 < (v-u)/2 := by linarith
  have h := section5_formula a b c d ((v-u)/2) ((u+v)/2) ha hb hc hd hp
  unfold section5 at h
  rw [integral_comp_sub_mul _ hp.ne', smul_eq_mul,
    show (u+v)/2 - (v-u)/2 * 1 = u by ring,
    show (u+v)/2 - (v-u)/2 * (-1) = v by ring] at h
  have he : signed5 a b c d ((v-u)/2) 4 (-((u+v)/2)) =
      fourth a b c d (ramp 4) (-u) - fourth a b c d (ramp 4) (-v) := by
    unfold signed5 fourth diffRamp
    ring_nf
  rw [he] at h
  field_simp at h
  linarith only [h]

private theorem reflect_diff {f p : ℝ → ℝ} {k : ℝ}
    (h : ∀ x, f x - k*f (-x) = p x) (a : ℝ) (x : ℝ) :
    diffRamp a f x - (-k)*diffRamp a f (-x) = diffRamp a p x := by
  unfold diffRamp
  rw [← h, ← h, neg_add, neg_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  ring_nf

private theorem fourth_zero (a b c d : ℝ) : fourth a b c d (ramp 4) 0 = 192*a*b*c*d := by
  have h (x : ℝ) : ramp 4 x - (-1)*ramp 4 (-x) = (fun y : ℝ => y^4) x := by
    unfold ramp
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
      ring
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
      ring
  have H := reflect_diff (reflect_diff (reflect_diff (reflect_diff h d) c) b) a 0
  have hp : fourth a b c d (fun y : ℝ => y^4) 0 = 384*a*b*c*d := by
    unfold fourth diffRamp
    ring
  unfold fourth at hp ⊢
  rw [hp, neg_zero] at H
  linarith only [H]

private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord1 {R : Type} (a b c d t : R) : row a b c d t 1 = b := rfl
private theorem coord2 {R : Type} (a b c d t : R) : row a b c d t 2 = c := rfl
private theorem coord3 {R : Type} (a b c d t : R) : row a b c d t 3 = d := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

theorem slab_total (a b c d t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    slabNum (allSigns.map liftI) (row a b c d t) =
      192*a*b*c*d*(1-(∫ s in (0:ℝ)..t, graphAt a b c d s)) := by
  have h : slabNum (allSigns.map liftI) (row a b c d t) =
      fourth a b c d (ramp 4) (-t) := by
    simp only [allSigns,List.map_cons,List.map_nil,slabNum,wall,liftI,
      coord0,coord1,coord2,coord3,coord4,fourth,diffRamp]
    norm_num
    ring_nf
  rw [h]
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · have H := integrate_graph a b c d 0 t ha hb hc hd ht
    rw [neg_zero, fourth_zero] at H
    linarith only [H]
  · simp [fourth_zero]
  · have H := integrate_graph a b c d t 0 ha hb hc hd ht
    rw [neg_zero, fourth_zero,integral_symm] at H
    linarith only [H]

#print axioms slab_total
end
end Cube4Maximum
