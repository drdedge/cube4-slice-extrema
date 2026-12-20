import SlabNear

namespace Cube4Maximum
open intervalIntegral

theorem pair_graph (a b c d t : ℝ) (hab : b ≤ a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (lo : a-b+c+d ≤ t) (hi : t ≤ a+b-c-d) :
    graphAt a b c d t = (a+b-t)/(2*a*b) := by
  have ha := hb.trans_le hab
  have bd (v w : ℝ) (hv : 0 ≤ v) (hw : w ∈ Set.uIcc (-1:ℝ) 1) :
      -v ≤ v*w ∧ v*w ≤ v := by
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hw
    constructor <;> nlinarith [hw.1,hw.2]
  unfold graphAt
  have e : (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, width a b (-t+d*z+c*y)) =
      ∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, ((a+b-t+d*z)+c*y)/b := by
    apply integral_congr
    intro z hz
    apply integral_congr
    intro y hy
    obtain ⟨_,_⟩ := bd d z hd hz
    obtain ⟨_,_⟩ := bd c y hc hy
    dsimp only
    rw [width_eq _ _ _ ha hb, max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have mean (u v : ℝ) : (∫ x in (-1:ℝ)..1, (u+v*x)/b) = 2*(u/b) := by
    have deriv (x : ℝ) : HasDerivAt (fun x => (u*x+v*x^2/2)/b) ((u+v*x)/b) x := by
      convert (((hasDerivAt_id' x).const_mul u).add
        ((((hasDerivAt_id' x).pow 2).const_mul v).div_const 2)).div_const b using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => deriv y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [e]
  simp only [mean,integral_const_mul]
  field_simp
  ring

/-- Merge the two smallest coordinates, preserving both objectives and ordering. -/
theorem merge_tail (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (hb : 0 < b)
    (lo : a-b+c+d ≤ t) (hi : t ≤ a+b-c-d) :
    let r := Real.sqrt (c^2+d^2)
    r ≤ b ∧ unitNormal ![a,b,r,0] ∧
      volumeAt ![a,b,c,d] t = volumeAt ![a,b,r,0] t ∧
      slabAt ![a,b,c,d] t = slabAt ![a,b,r,0] t := by
  let r := Real.sqrt (c^2+d^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have sq : r^2 = c^2+d^2 := Real.sq_sqrt (by positivity)
  have hc := hd.trans hcd
  have sm : r ≤ c+d := by nlinarith [mul_nonneg hc hd]
  have rb : r ≤ b := by linarith
  have l : a-b+r+0 ≤ t := by linarith
  have u : t ≤ a+b-r-0 := by linarith
  have n : a^2+b^2+r^2+(0:ℝ)^2=1 := by linarith
  have x : unitNormal ![a,b,c,d] := by rw [unitNormal,Fin.sum_univ_four]; exact hn
  have y : unitNormal ![a,b,r,0] := by rw [unitNormal,Fin.sum_univ_four]; exact n
  refine ⟨rb,y,?_,?_⟩
  · rw [volumeAt_graph _ _ x,volumeAt_graph _ _ y,mag_of_sorted _ hab hbc hcd hd,
        mag_of_sorted _ hab rb hr le_rfl]
    exact (pair_graph _ _ _ _ _ hab hb hc hd lo hi).trans
      (pair_graph _ _ _ _ _ hab hb hr le_rfl l u).symm
  · rw [slab_chamber _ _ _ _ _ hab hbc hcd hd hn hb lo hi,
        slab_chamber _ _ _ _ _ hab rb hr le_rfl n hb l u,sq]
    ring


/-- Up to an additive constant and positive scalar, this is the slab complement
on the unit sphere in the four-sign chamber. -/
noncomputable def pairCost (t a b : ℝ) :=
  (2*(a+b)^2-6*t*(a+b)+3*t^2+1)/(a*b)

theorem slab_cost (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (hb : 0 < b)
    (lo : a-b+c+d ≤ t) (hi : t ≤ a+b-c-d) :
    slabAt ![a,b,c,d] t = 5/6 - pairCost t a b / 12 := by
  have ha := hb.trans_le hab
  rw [slab_chamber _ _ _ _ _ hab hbc hcd hd hn hb lo hi]
  unfold pairCost
  field_simp
  linarith

private theorem cost_eq (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : IsLocalExtr (fun x => pairCost t x b) a) :
    a*(4*(a+b)-6*t) = 2*(a+b)^2-6*t*(a+b)+3*t^2+1 := by
  have d := hasDerivAt_id' a
  have e := d.add_const b
  have deriv := (((((e.pow 2).const_mul 2).sub (e.const_mul (6*t))).add_const
    (3*t^2)).add_const 1).div (d.mul_const b) (by positivity)
  have eq := h.hasDerivAt_eq_zero deriv
  rw [div_eq_zero_iff] at eq
  have z := eq.resolve_right (by positivity)
  norm_num [Pi.sub_apply] at z
  apply mul_right_cancel₀ hb.ne'
  linarith

theorem pair_stationary (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x : IsLocalExtr (fun u => pairCost t u b) a)
    (y : IsLocalExtr (fun v => pairCost t a v) b) :
    (a=b ∧ 3*t*(a+b)=3*t^2+1) ∨ (2*(a+b)=3*t ∧ 3*t^2=2) := by
  have h := cost_eq a b t ha hb x
  have g := cost_eq b a t hb ha (by
    convert y using 1
    funext z
    simp [pairCost,add_comm z a,mul_comm z a])
  rw [add_comm b a] at g
  rcases eq_or_ne a b with rfl|ne
  · left
    exact ⟨rfl,by linarith⟩
  · right
    have f := mul_left_cancel₀ (sub_ne_zero.mpr ne)
      (show (a-b)*(2*(a+b)) = (a-b)*(3*t) by linarith)
    exact ⟨f,by nlinarith [congrArg (fun z => z*t) f,congrArg (fun z => z^2) f, congrArg (fun z => z*a) f]⟩

#print axioms pair_stationary
#print axioms slab_cost

#print axioms merge_tail
end Cube4Maximum
