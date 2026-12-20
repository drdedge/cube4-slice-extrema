import VariableMaximum
import EndTail

/- At the upper endpoint the strict chamber inequality still gives
   enough room for the perturbation in SymParam, even at equality
   in the comparison with the two-coordinate competitor. -/
namespace Cube4Maximum
set_option maxHeartbeats 2000000
private theorem top_tie_at_end (a b c d t F : ℝ) (ha : a ≤ 1) (hab : b ≤ a) (hbc : c ≤ b)
    (hc : 0 ≤ c) (hd : 1 < 2*d*F)
    (hn : a^2+b^2+c^2+d^2 = 1) (he : chamber a b c d t = 48*a*b*c*d*F)
    (cap : LocalCap a b c d t F) : a = b := by
  apply Classical.byContradiction
  intro h
  obtain ⟨r,hr,cap⟩ := cap
  have hgap : b < a := by grind
  obtain ⟨u,hu,hu1,hu2⟩ := small_step r (a-b) hr (by grind)
  obtain ⟨X,Y,Z,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := perturb a b c u hgap hbc hc ha hu hu2
  have hbound := cap X Y Z d (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [fixed_triple,h1,h2] at hbound
  rw [fixed_triple] at he
  have hz := mul_pos (show 0 < a*b*c-X*Y*Z by grind)
    (show 0 < 48*d*F-24 by grind)
  grind


private theorem symmetry_at_end (a b c d t F : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hw : a+b-c-d < t)
    (ht : t ≤ 1 / Real.sqrt 13) (hf : Real.sqrt 13 ≤ 3*F) (hn : a^2+b^2+c^2+d^2 = 1)
    (he : chamber a b c d t = 48*a*b*c*d*F)
    (cap : LocalCap a b c d t F) : a = b ∧ b = c := by
  let q := Real.sqrt 13
  have qp : 0 < q := by unfold q; positivity
  have qs : q^2 = 13 := Real.sq_sqrt (by norm_num)
  have hq : t ≤ q/13 := by
    have h : 1/q = q/13 := by field_simp; linarith
    exact le_of_le_of_eq ht h
  change q ≤ 3*F at hf
  have hc0 : 0 ≤ c := hd.trans hcd
  have hc1 : 3*q/26 < c := by
    by_contra! hh
    have h1 : a^2+b^2 ≤ (a+b-c)^2+c^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hbc.trans hab)) (sub_nonneg.mpr hbc)]
    have h2 : (a+b-c)^2 < (5*q/26)^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have h3 : c^2 ≤ (3*q/26)^2 := pow_le_pow_left₀ hc0 hh 2
    have h4 : d^2 ≤ c^2 := pow_le_pow_left₀ hd hcd 2
    linarith
  have hc : 1 < 2*c*F := by
    nlinarith only [qs,mul_lt_mul_of_pos_right hc1 (show 0 < F by linarith),
      mul_le_mul_of_nonneg_left hf qp.le]
  have haF : 1 < 2*a*F := by
    nlinarith only [hc,mul_le_mul_of_nonneg_right (hbc.trans hab) (show 0 ≤ F by linarith)]
  have ha : a ≤ 1 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
  obtain ⟨r,hr,cap⟩ := cap
  constructor
  · refine top_tie_at_end a b d c t F ha hab (by grind) hd hc (by grind) ?_ ?_
    · unfold chamber at he ⊢
      grind
    refine ⟨r,hr,?_⟩
    intro X Y W Z h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hb := cap X Y Z W h1 h2 h3 h4 h7 h8 h5 h6 (by grind)
    unfold chamber at hb ⊢
    grind
  · refine top_tie_at_end b c d a t F (by grind) hbc hcd hd haF (by grind) ?_ ?_
    · unfold chamber at he ⊢
      grind
    refine ⟨r,hr,?_⟩
    intro Y Z W X h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hb := cap X Y Z W h7 h8 h1 h2 h3 h4 h5 h6 (by grind)
    unfold chamber at hb ⊢
    grind


private theorem ordered_bound (a b c d : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) :
    graphAt a b c d (1 / Real.sqrt 13) ≤ Real.sqrt 13 / 3 := by
  let v := pack (a,b,c,d)
  have h : unitNormal v := by unfold unitNormal; rw [Fin.sum_univ_four]; exact hn
  have m : mag v = v := mag_of_sorted _ hab hbc hcd hd
  have l := IntervalA.upper_tie.1 v h
  rw [volumeAt_graph v _ h,m] at l
  exact l

theorem no_inside_max (a b c d : ℝ) (hx : (a,b,c,d) ∈ orderedSphere)
    (he : graphAt a b c d (1 / Real.sqrt 13) = Real.sqrt 13 / 3) :
    ¬(a+b-c-d < 1 / Real.sqrt 13 ∧ 1 / Real.sqrt 13 < -a+b+c+d) := by
  let t := 1 / Real.sqrt 13
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = 1/13 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13),one_pow]
  change graphAt a b c d t = _ at he
  change b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d ∧ a^2+b^2+c^2+d^2=1 at hx
  obtain ⟨ab,bc,cd,d0,nx⟩ := hx
  change ¬(a+b-c-d < t ∧ t < -a+b+c+d)
  rintro ⟨low,up⟩
  have hd : 0 < d := by linarith
  have tie : a = b ∧ b = c := by
    apply symmetry_at_end a b c d t (Real.sqrt 13 / 3) ab bc cd d0 low le_rfl
      (by linarith) nx
    · rw [graph_chamber a b c d t ab bc cd hd ht low.le up.le,he]
    apply sorted_cap a b c d t _ ab bc cd hd low up
    intro A B C D AB BC CD D0 n lo high
    have pd : 0 < D := by
      by_contra! h
      rw [show A = t by linarith,show B = t by linarith,show C = t by linarith,
          show D = 0 by linarith] at n
      nlinarith
    rw [graph_chamber A B C D t AB BC CD pd ht lo high]
    have pc := pd.trans_le CD
    have pb := pc.trans_le BC
    have pa := pb.trans_le AB
    exact mul_le_mul_of_nonneg_left (ordered_bound A B C D AB BC CD D0 n) (by positivity)
  obtain ⟨rfl,rfl⟩ := tie
  have ha := hd.trans_le cd
  obtain ⟨hv,_⟩ := ratio_param a d t hd cd nx ht low.le up.le
  have half : 1/2 < d/a := by
    rw [lt_div_iff₀ ha]
    by_contra! h
    have e : d^2 ≤ (a/2)^2 := pow_le_pow_left₀ hd.le (by linarith) 2
    have g : (a/2)^2 < t^2 := pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    linarith

  exact (IntervalA.end_tail (d/a) half ((div_le_one ha).mpr cd)).ne (hv.symm.trans he)

#print axioms no_inside_max
end Cube4Maximum
