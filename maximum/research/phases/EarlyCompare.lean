import EarlyBound
import PairSection
import Formula
import Gap

namespace Cube4Maximum.Early
open Set
noncomputable section
set_option maxHeartbeats 2000000

def pair (t : ℝ) := 2/(Real.sqrt (2-t^2)+t)
def diagonal (t : ℝ) := 4/3-2*t^2+t^3

private def p (t : ℝ) := -18*t^8+72*t^7-54*t^6-120*t^5+204*t^4-24*t^3-128*t^2+48*t-4

private theorem increasing : StrictMonoOn p (Icc 0 (7/50)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold p
    fun_prop
  rw [interior_Icc]
  rintro t ⟨hl,hu⟩
  have e : deriv p t = -144*t^7+504*t^6-324*t^5-600*t^4+816*t^3-72*t^2-256*t+48 := by
    unfold p
    simp (disch := fun_prop)
    ring
  rw [e]
  have b (n : ℕ) := pow_le_pow_left₀ hl.le hu.le n
  linarith only [b 1,b 2,b 4,b 5,b 7,show 0 < t^3 by positivity,show 0 < t^6 by positivity]

private theorem upper (t : ℝ) (hl : 7/50 ≤ t) (hu : t ≤ 13/50) : 0 < p t := by
  have hp : 0 ≤ t := by linarith
  have b (n : ℕ) := pow_le_pow_left₀ hp hu n
  have q : 0 < 18*t^6-324*t^5/5+34281*t^4/1250+416652*t^3/3125
      -473958771*t^2/3125000-324374103*t/7812500+913380606961/7812500000 := by
    linarith only [hu,b 2,b 5,show 0 ≤ t^6 by positivity,
      show 0 ≤ t^4 by positivity,show 0 ≤ t^3 by positivity]
  unfold p
  linarith only [hu,mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) q.le]

private theorem sign (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 13/50) :
    (pair t ≤ diagonal t ↔ 0 ≤ p t) ∧ (diagonal t ≤ pair t ↔ p t ≤ 0) := by
  let r := Real.sqrt (2-t^2)
  have hh : 0 < 2-t^2 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hs : r^2 = 2-t^2 := Real.sq_sqrt hh.le
  have lo : 0 < diagonal t := by unfold diagonal; nlinarith [show 0 ≤ t^3 by positivity]
  have hi : diagonal t ≤ 2 := by unfold diagonal; nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]
  have pos : 0 < 9*(diagonal t*r+(2-diagonal t*t)) := by
    nlinarith [mul_pos lo hr,mul_le_mul_of_nonneg_right hi ht]
  have e : p t = 9*(diagonal t*r+(2-diagonal t*t)) * (diagonal t*(r+t)-2) := by
    unfold p diagonal
    linear_combination -9*(4/3-2*t^2+t^3)^2 * hs
  have d : 0 < Real.sqrt (2-t^2)+t := add_pos_of_pos_of_nonneg hr ht
  have hle (x y : ℝ) (h : 0 < x) : x*y ≤ 0 ↔ y ≤ 0 := by
    simpa using (show x*y ≤ x*0 ↔ y ≤ 0 from mul_le_mul_iff_right₀ h)
  unfold pair
  rw [div_le_iff₀ d,le_div_iff₀ d,e,mul_nonneg_iff_of_pos_left pos,
    hle _ _ pos,sub_nonneg,sub_nonpos]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- The two candidate values cross exactly once on this interval. -/
theorem crossing :
    ∃ u : ℝ, 125055/1000000 < u ∧ u < 125056/1000000 ∧
      ∀ t ∈ Icc (0:ℝ) (13/50),
      (pair t ≤ diagonal t ↔ u ≤ t) ∧ (diagonal t ≤ pair t ↔ t ≤ u) := by
  have low : p (125055/1000000) < 0 := by norm_num [p]
  have high : 0 < p (125056/1000000) := by norm_num [p]
  obtain ⟨u,⟨hl,hh⟩,he⟩ := intermediate_value_Icc (by norm_num : (125055:ℝ)/1000000 ≤ 125056/1000000)
    (show ContinuousOn p _ by unfold p; fun_prop) (show (0:ℝ) ∈ Icc _ _ from ⟨low.le,high.le⟩)
  refine ⟨u,hl.lt_of_ne (fun h => low.ne (h.symm ▸ he)),hh.lt_of_ne (fun h => high.ne' (h ▸ he)),?_⟩
  rintro t ⟨ht,hu⟩
  rw [(sign t ht hu).1,(sign t ht hu).2]
  rcases le_total t (7/50) with h|h
  · have a : u ∈ Icc (0:ℝ) (7/50) := ⟨by linarith,by linarith⟩
    have b : t ∈ Icc (0:ℝ) (7/50) := ⟨ht,h⟩
    exact ⟨by simpa [he] using increasing.le_iff_le a b,
      by simpa [he] using increasing.le_iff_le b a⟩
  · have hp := upper t h hu
    exact ⟨iff_of_true hp.le (by linarith),iff_of_false hp.not_ge (by linarith)⟩

#print axioms crossing

def two (t : ℝ) : Vector4 :=
  ![(Real.sqrt (2-t^2)+t)/2,(Real.sqrt (2-t^2)-t)/2,0,0]

def four : Vector4 := ![1/2,1/2,1/2,1/2]

private theorem invariant (x y : Vector4) (hx : unitNormal x) (hy : unitNormal y)
    (h : orbit x y) (t : ℝ) : volumeAt x t = volumeAt y t := by
  rw [volumeAt_graph x t hx,volumeAt_graph y t hy,(orbit_iff x y).mp h]

theorem candidates (t : ℝ) (ht : 0 < t) (hu : t ≤ 13/50) :
    (unitNormal (two t) ∧ volumeAt (two t) t = pair t) ∧
    (unitNormal four ∧ volumeAt four t = diagonal t) := by
  let r := Real.sqrt (2-t^2)
  have sq : r^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
  have rp : t < r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have ab : (r-t)/2 ≤ (r+t)/2 := by linarith
  have b : 0 ≤ (r-t)/2 := by linarith
  have n : ((r+t)/2)^2+((r-t)/2)^2 = 1 := by nlinarith
  have ny : unitNormal (two t) := by simpa [two,unitNormal,Fin.sum_univ_four,r] using n
  have nf : unitNormal four := by norm_num [four,unitNormal,Fin.sum_univ_four]
  refine ⟨⟨ny,(PairSection.low ab b n ht.le (by linarith)).2.2.2.mpr (by ring)⟩,nf,?_⟩
  rw [volumeAt_graph four t nf,mag_of_sorted four (by norm_num [four])
    (by norm_num [four]) (by norm_num [four]) (by norm_num [four])]
  change graphAt (1/2) (1/2) (1/2) (1/2) t = _
  have h := graph_chamber (1/2) (1/2) (1/2) (1/2) t le_rfl le_rfl le_rfl
    (by norm_num) ht (by linarith) (by linarith)
  unfold chamber at h
  unfold diagonal
  linarith only [h]

#print axioms candidates

/-- The maximum value and both equality classes, including the tie. -/
theorem maximum (x : Vector4) (hx : unitNormal x) {t : ℝ} (ht : 0 < t) (hu : t ≤ 4/23) :
    volumeAt x t ≤ max (pair t) (diagonal t) ∧
      (volumeAt x t = max (pair t) (diagonal t) ↔
        (diagonal t ≤ pair t ∧ orbit x (two t)) ∨ (pair t ≤ diagonal t ∧ orbit x four)) := by
  obtain ⟨ab,bc,cd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  obtain ⟨⟨ny,ey⟩,nf,ef⟩ := candidates t ht (by linarith)
  have ⟨bound,eq⟩ := early_bound _ _ _ _ _ ab bc cd hd hn ht.le hu
  refine ⟨by rw [volumeAt_graph x t hx]; exact bound,?_⟩
  constructor
  · intro ex
    have g := (volumeAt_graph x t hx).symm.trans ex
    rcases eq g with c|a
    · have d : mag x 3 = 0 := by linarith
      rw [c,d] at g hn
      norm_num at hn
      have hb : 0 ≤ mag x 1 := by linarith
      have hpair : unitNormal ![mag x 0,mag x 1,0,0] := by
        simpa [unitNormal,Fin.sum_univ_four] using hn
      have e : volumeAt ![mag x 0,mag x 1,0,0] t = max (pair t) (diagonal t) := by
        rw [volumeAt_graph _ t hpair,mag_of_sorted ![mag x 0,mag x 1,0,0] ab hb le_rfl le_rfl]
        exact g
      obtain ⟨_,up,_,iff⟩ := PairSection.low ab hb hn ht.le (by linarith)
      have h : max (pair t) (diagonal t) ≤ pair t := e.symm.trans_le up
      have diff := iff.mp (e.trans (max_eq_left ((le_max_right _ _).trans h)))
      let r := Real.sqrt (2-t^2)
      have sq : r^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
      have sum : mag x 0 + mag x 1 = r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
      refine .inl ⟨(le_max_right _ _).trans h,?_⟩
      exact (orbit_sorted_iff x ((r+t)/2) ((r-t)/2) 0 0 (by linarith) (by linarith)
        le_rfl le_rfl).mpr ⟨by linarith,by linarith,c,d⟩
    · have h : mag x 0 = 1/2 := by
        rw [show mag x 1 = mag x 0 by linarith, show mag x 2 = mag x 0 by linarith,
          ← a] at hn
        nlinarith
      have o : orbit x four :=
        (orbit_sorted_iff x (1/2) (1/2) (1/2) (1/2) le_rfl le_rfl le_rfl (by norm_num)).mpr
          ⟨h,by linarith,by linarith,by linarith⟩
      exact .inr ⟨(le_max_left _ _).trans_eq (ex.symm.trans ((invariant x four hx nf o t).trans ef)),o⟩
  · rintro (⟨h,o⟩|⟨h,o⟩)
    · rw [invariant x _ hx ny o,ey,max_eq_left h]
    · rw [invariant x _ hx nf o,ef,max_eq_right h]

#print axioms maximum

theorem phase :
    ∃ u : ℝ, 125055/1000000 < u ∧ u < 125056/1000000 ∧
      ∀ t : ℝ, 0 < t → t ≤ 4/23 →
        (∃ y : Vector4, unitNormal y ∧ volumeAt y t = max (pair t) (diagonal t)) ∧
        ∀ x : Vector4, unitNormal x →
          volumeAt x t ≤ max (pair t) (diagonal t) ∧
          (volumeAt x t = max (pair t) (diagonal t) ↔
            (t ≤ u ∧ orbit x (two t)) ∨ (u ≤ t ∧ orbit x four)) := by
  obtain ⟨u,hl,hh,comp⟩ := crossing
  refine ⟨u,hl,hh,?_⟩
  intro t ht hu
  obtain ⟨l,r⟩ := comp t ⟨ht.le,by linarith⟩
  obtain ⟨⟨ny,ey⟩,nf,ef⟩ := candidates t ht (by linarith)
  constructor
  · rcases le_total t u with h|h
    · exact ⟨two t,ny,ey.trans (max_eq_left (r.mpr h)).symm⟩
    · exact ⟨four,nf,ef.trans (max_eq_right (l.mpr h)).symm⟩
  · intro x hx
    rw [← r,← l]
    exact maximum x hx ht hu

#print axioms phase
end
end Cube4Maximum.Early
