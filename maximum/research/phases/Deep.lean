import Support
import MinOrbit
import Formula

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 1800000

private theorem three_le (a b c d t : ℝ) (n : a^2+b^2+c^2+d^2=1)
    (ht : Real.sqrt 3 ≤ t) : a+b+c ≤ t := by
  apply le_trans _ ht
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ),
    sq_nonneg d, sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

private noncomputable def cap (a b c d t : ℝ) := (a+b+c+d-t)^3 / (a*b*c*d)

/-- Averaging two squared coefficients strictly improves a positive cap
unless the coefficients already agree. -/
private theorem smooth (a b c d r t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (rs : 2*r^2=a^2+b^2)
    (n : a^2+b^2+c^2+d^2=1) (at₁ : Real.sqrt 3 ≤ t+a/2) (at₂ : Real.sqrt 3 ≤ t+b/2)
    (h : t < a+b+c+d) :
    cap a b c d t ≤ cap r r c d t ∧ (cap a b c d t = cap r r c d t → a=b) ∧
    t < r+r+c+d := by
  let w := a+b+c+d-t
  let u := 2*r-a-b
  have hw : 0 < w := sub_pos.mpr h
  have wa : w ≤ 3*a/2 := by
    have := three_le b c d a _ (by linarith) at₁
    unfold w; linarith
  have wb : w ≤ 3*b/2 := by
    have := three_le a c d b _ (by linarith) at₂
    unfold w; linarith
  have hu : 0 ≤ u := by unfold u; nlinarith [sq_nonneg (a-b)]
  have post : r+r+c+d-t = w+u := by unfold w u; ring
  refine ⟨?_,?_,sub_pos.mp (post.symm ▸ add_pos_of_pos_of_nonneg hw hu)⟩
  all_goals
    by_cases eq : a=b
    · have er : r=a := by nlinarith
      simp [er,eq]
    have up : 0 < u := by unfold u; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr eq)]
    have bound : (2*r+a+b)*w ≤ 6*a*b := by
      rcases le_total a b with ab | ba
      · have z : 2*r+a+b ≤ 4*b := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right z hw.le, mul_le_mul_of_nonneg_left wa hb.le]
      · have z : 2*r+a+b ≤ 4*a := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right z hw.le, mul_le_mul_of_nonneg_left wb ha.le]
    have gain : w*r*r ≤ (w+3*u)*a*b := by
      have id : 2*(r*r-a*b) = u*(2*r+a+b) := by unfold u; nlinarith
      linarith only [congrArg (fun z => z*w) id, mul_le_mul_of_nonneg_right bound up.le]
    have strict : cap a b c d t < cap r r c d t := by
      unfold cap
      rw [post, div_lt_div_iff₀ (by positivity) (by positivity)]
      change w^3*(r*r*c*d) < _
      linarith only [mul_le_mul_of_nonneg_right gain (show 0 ≤ w^2*c*d by positivity),
        show 0 < (3*w*u^2+u^3)*a*b*c*d by positivity]
    first | exact strict.le | exact fun e => (strict.ne e).elim

private theorem cap_best (a b c d t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1)
    (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (ht : Real.sqrt 3 ≤ t+d/2) (h : t < a+b+c+d) :
    cap a b c d t ≤ 16*(2-t)^3 ∧ (cap a b c d t = 16*(2-t)^3 →
      a=1/2 ∧ b=1/2 ∧ c=1/2 ∧ d=1/2) := by
  let r := Real.sqrt ((a^2+b^2)/2)
  let q := Real.sqrt ((c^2+d^2)/2)
  have hr : 0 < r := by unfold r; positivity
  have hq : 0 < q := by unfold q; positivity
  have rs : 2*r^2=a^2+b^2 := by unfold r; rw [Real.sq_sqrt (by positivity)]; ring
  have qs : 2*q^2=c^2+d^2 := by unfold q; rw [Real.sq_sqrt (by positivity)]; ring
  have dq : d ≤ q := by nlinarith
  have dr : d ≤ r := by nlinarith
  obtain ⟨l₁,e₁,h₁⟩ := smooth a b c d r t ha hb hc hd hr rs n (by linarith) (by linarith) h
  obtain ⟨l₂,e₂,h₂⟩ := smooth c d r r q t hc hd hr hr hq qs (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨l₃,e₃,h₃⟩ := smooth r q r q (1/2) t hr hq hr hq (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨l₄,_,_⟩ := smooth r q (1/2) (1/2) (1/2) t hr hq (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show cap c d r r t = cap r r c d t by unfold cap; ring,
    show cap q q r r t = cap r q r q t by unfold cap; ring] at l₂ e₂
  rw [show cap r q (1/2) (1/2) t = cap (1/2) (1/2) r q t by unfold cap; ring,
    show cap (1/2) (1/2) (1/2) (1/2) t = 16*(2-t)^3 by unfold cap; ring] at l₄
  refine ⟨l₁.trans (l₂.trans (l₃.trans l₄)),fun eq => ?_⟩
  have ab := e₁ (by linarith)
  have cd := e₂ (by linarith)
  have rq := e₃ (by linarith)
  subst b d
  have eqs : a^2 = c^2 := by rw [rq] at rs; linarith
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord1 {R : Type} (a b c d t : R) : row a b c d t 1 = b := rfl
private theorem coord2 {R : Type} (a b c d t : R) : row a b c d t 2 = c := rfl
private theorem coord3 {R : Type} (a b c d t : R) : row a b c d t 3 = d := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

private theorem graph_cap (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b)
    (cd : d ≤ c) (hd : 0 < d) (ht : 0 < t) (low : a+b+c-d < t) (h : t < a+b+c+d) :
    48*graphAt a b c d t = cap a b c d t := by
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have e := graph_total a b c d t ha hb hc hd
  simp only [allSigns,List.map_cons,List.map_nil,total,cuts,term,wall,liftI,
    coord0,coord1,coord2,coord3,coord4] at e
  norm_num at e
  simp (disch := linarith) only [ite_eq_right,add_zero] at e
  rw [ite_eq_left h.le] at e
  unfold cap
  field_simp
  apply mul_left_cancel₀ ht.ne'
  linarith only [e]

theorem deep_cap_max (x : Vector4) (t : ℝ) (hx : unitNormal x) (ht : Real.sqrt 3 ≤ t + mag x 3/2)
    (hu : t < 2) : volumeAt x t ≤ (2-t)^3/3 ∧
    (volumeAt x t = (2-t)^3/3 ↔ orbit x ![1/2,1/2,1/2,1/2]) := by
  obtain ⟨ab,bc,cd,d⟩ := mag_sorted x
  have n := mag_unit x hx
  have half : 1 < t := by
    have : mag x 3 ≤ 1 := by nlinarith [sq_nonneg (mag x 0),sq_nonneg (mag x 1),sq_nonneg (mag x 2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have O := orbit_sorted_iff x (1/2) (1/2) (1/2) (1/2) le_rfl le_rfl le_rfl (by norm_num)
  have back : orbit x ![1/2,1/2,1/2,1/2] → volumeAt x t = (2-t)^3/3 := by
    rw [O]
    rintro ⟨e,f,g,h⟩
    rw [volumeAt_graph x _ hx, e,f,g,h]
    have eq := graph_cap (1/2) (1/2) (1/2) (1/2) t le_rfl le_rfl le_rfl
      (by norm_num) (by linarith) (by linarith) (by linarith)
    unfold cap at eq
    field_simp at eq
    linarith only [eq]
  rcases le_or_gt (mag x 0 + mag x 1 + mag x 2 + mag x 3) t with h|h
  · have s : ∑ i, |x i| ≤ t := by
      rw [← Equiv.sum_comp (orderAbs x) (fun i => |x i|), Fin.sum_univ_four]
      exact h
    have z := (section_zero_iff x hx t (by linarith)).mpr s
    have v : volumeAt x t = 0 := by
      rw [← hausdorff_real x t hx]
      exact (congrArg ENNReal.toReal z).trans ENNReal.toReal_zero
    have lt : volumeAt x t < (2-t)^3/3 := by
      rw [v]
      exact div_pos (pow_pos (sub_pos.mpr hu) _) (by norm_num)
    exact ⟨lt.le, ⟨fun e => (lt.ne e).elim,back⟩⟩
  have low := three_le _ _ _ _ _ n ht
  have hd : 0 < mag x 3 := by linarith
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have e := graph_cap _ _ _ _ _ ab bc cd hd (by linarith) (by linarith) h
  obtain ⟨bnd,eq⟩ := cap_best _ _ _ _ _ (hb.trans_le ab) hb hc hd n ab bc cd ht h
  rw [← volumeAt_graph x t hx] at e
  exact ⟨by linarith only [e,bnd], ⟨fun he => O.mpr (eq (by linarith only [e,he])),back⟩⟩

theorem deep_max (x : Vector4) (t : ℝ) (hx : unitNormal x) (ht : Real.sqrt 3 ≤ t)
    (hu : t < 2) : volumeAt x t ≤ (2-t)^3/3 ∧
    (volumeAt x t = (2-t)^3/3 ↔ orbit x ![1/2,1/2,1/2,1/2]) := by
  exact deep_cap_max x t hx (by linarith [(mag_sorted x).2.2.2]) hu

#print axioms deep_max
end Cube4Maximum
