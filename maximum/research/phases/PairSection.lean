import Pair

namespace Cube4Maximum.PairSection
noncomputable section
set_option maxHeartbeats 1200000

def peak (t : ℝ) := min (Real.sqrt 2) (t + Real.sqrt (t^2-1))
def tail (s t : ℝ) := (s-t)/(s^2-1)

variable {a b t : ℝ}

private theorem rt : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
private theorem rt1 : 1 < Real.sqrt 2 := by nlinarith [rt, Real.sqrt_nonneg 2]

private theorem formula (ab : b ≤ a) (hb : 0 ≤ b) (n : a^2+b^2=1) (ht : 0 ≤ t) :
    volumeAt ![a,b,0,0] t =
      if t ≤ a-b then 1/a else max (a+b-t) 0 / ((a+b)^2-1) := by
  have ha : 0 < a := by nlinarith
  have un : unitNormal ![a,b,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using n
  rw [volumeAt_graph _ _ un, mag_of_sorted _ ab hb le_rfl le_rfl]
  change graphAt a b 0 0 t = _
  simp only [graphAt,zero_mul,add_zero,intervalIntegral.integral_const,smul_eq_mul]
  rcases hb.eq_or_lt with h|h
  · subst b
    have e : a = 1 := by nlinarith
    subst a
    by_cases l : t ≤ 1
    · simp [width, abs_of_nonneg ht,l,intervalIntegral.integral_const]
      ring
    · simp [width, abs_of_nonneg ht,l]
  rw [width_eq a b _ ha h, max_eq_right (by linarith : -a + -t + b ≤ 0),
    max_eq_right (by linarith : -a + -t - b ≤ 0)]
  split
  · rw [max_eq_left (by linarith : 0 ≤ a + -t + b),
      max_eq_left (by linarith : 0 ≤ a + -t - b)]
    field_simp
    ring
  · rw [max_eq_right (by linarith : a + -t - b ≤ 0),
      show (a+b)^2-1=2*a*b by nlinarith,show a + -t + b = a+b-t by ring]
    field_simp
    ring

private theorem low_tail {s p : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hs : 1 < s)
    (u : s ≤ Real.sqrt 2) (hp : 1 ≤ p) (sp : p < s) (n : p^2+t^2=2) :
    Real.sqrt 2-t ≤ tail s t ∧ (tail s t = Real.sqrt 2-t ↔ s = Real.sqrt 2) ∧
    tail s t < 2/(p+t) := by
  have den : 0 < s^2-1 := by nlinarith
  have f : s-t-(Real.sqrt 2-t)*(s^2-1) =
      (Real.sqrt 2-s)*((Real.sqrt 2-t)*(s+Real.sqrt 2)-1) := by
    linear_combination (t-Real.sqrt 2)*rt
  have pos : 0 < (Real.sqrt 2-t)*(s+Real.sqrt 2)-1 := by
    nlinarith [rt,mul_pos (sub_pos.mpr rt1) (sub_pos.mpr hs),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ s+Real.sqrt 2 by linarith [rt1])]
  unfold tail
  rw [le_div_iff₀ den, div_eq_iff den.ne', div_lt_div_iff₀ den (by linarith : 0 < p+t)]
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr u) pos.le], ?_, ?_⟩
  · rw [← sub_eq_zero, f,mul_eq_zero,sub_eq_zero]
    exact ⟨fun h => (h.resolve_right pos.ne').symm,fun h => Or.inl h.symm⟩
  · nlinarith [mul_pos (sub_pos.mpr sp) (show 0 < 2*s+p-t by linarith)]

/-- Below and at the face offset the maximum is exactly at the kink. -/
theorem low (ab : b ≤ a) (hb : 0 ≤ b) (n : a^2+b^2=1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let v := volumeAt ![a,b,0,0] t
    let l := Real.sqrt 2-t
    let m := 2/(Real.sqrt (2-t^2)+t)
    min 1 l ≤ v ∧ v ≤ m ∧
      (v = min 1 l ↔ (b=0 ∧ 1 ≤ l) ∨ (a=b ∧ l ≤ 1)) ∧ (v = m ↔ a-b=t) := by
  dsimp only
  let p := Real.sqrt (2-t^2)
  have hp : p^2+t^2=2 := by unfold p; rw [Real.sq_sqrt (by nlinarith)]; ring
  have p1 : 1 ≤ p := by nlinarith [show 0 ≤ p from Real.sqrt_nonneg _]
  have ha : 0 < a := by nlinarith
  have sum : 1 ≤ a+b := by nlinarith
  have ub : a+b ≤ Real.sqrt 2 := by nlinarith [rt,rt1]
  have diag : a+b = Real.sqrt 2 ↔ a=b := by
    constructor <;> intro h <;> nlinarith [rt,rt1]
  rw [formula ab hb n ht]
  split
  next h =>
    have bound : 1 ≤ 1/a := (le_div_iff₀ ha).mpr (by nlinarith)
    have eq : 1/a = 1 ↔ b=0 := by
      rw [div_eq_iff ha.ne']
      constructor <;> intro l <;> nlinarith
    have cmp : p+t ≤ 2*a ∧ (p+t=2*a ↔ a-b=t) := by
      have f : (2*a-t)^2-p^2 = 2*(a-b-t)*(a+b-t) := by nlinarith
      have g : 0 ≤ a+b-t := by linarith
      refine ⟨by nlinarith [mul_nonneg (show 0 ≤ a-b-t by linarith) g], ?_⟩
      constructor
      · intro e
        by_contra! l
        nlinarith [mul_pos (sub_pos.mpr (h.lt_of_ne l.symm)) (show 0 < a+b-t by linarith [h.lt_of_ne l.symm])]
      · intro e
        nlinarith
    have pt : 0 < Real.sqrt (2-t^2)+t := by change 0 < p+t; linarith
    rw [div_le_div_iff₀ ha pt, div_eq_div_iff ha.ne' pt.ne',one_mul]
    refine ⟨(min_le_left _ _).trans bound, cmp.1, ?_, cmp.2⟩
    have l := min_le_left (1:ℝ) (Real.sqrt 2-t)
    constructor
    · intro e
      exact Or.inl ⟨eq.mp (by linarith),by linarith [min_le_right (1:ℝ) (Real.sqrt 2-t)]⟩
    · rintro (⟨e,ll⟩|⟨e,ll⟩)
      · rw [eq.mpr e,min_eq_left ll]
      · linarith [rt1]
  next h =>
    push Not at h
    have sp : p < a+b := by nlinarith
    have r := low_tail ht hu (p1.trans_lt sp) ub p1 sp hp
    rw [max_eq_left (by linarith : 0 ≤ a+b-t)]
    refine ⟨(min_le_right _ _).trans r.1, r.2.2.le, ?_, iff_of_false r.2.2.ne h.ne⟩
    change tail (a+b) t = _ ↔ _
    have l := min_le_right (1:ℝ) (Real.sqrt 2-t)
    constructor
    · intro e
      have v := r.1
      exact Or.inr ⟨diag.mp (r.2.1.mp (by linarith)),by linarith [min_le_left (1:ℝ) (Real.sqrt 2-t)]⟩
    · rintro (⟨e,_⟩|⟨e,ll⟩)
      · nlinarith
      · rw [r.2.1.mpr (diag.mpr e),min_eq_right ll]

private theorem peak_spec (ht : 1 < t) (hu : t < Real.sqrt 2) :
    t < peak t ∧ peak t ≤ Real.sqrt 2 := by
  exact ⟨lt_min hu (lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by nlinarith))),min_le_left _ _⟩

private theorem high_tail {s : ℝ} (ht : 1 < t) (hu : t < Real.sqrt 2) (hs : t < s)
    (hs' : s ≤ Real.sqrt 2) (hne : s ≠ peak t) :
    tail s t < tail (peak t) t := by
  obtain ⟨l,u⟩ := peak_spec ht hu
  unfold tail
  rw [div_lt_div_iff₀ (by nlinarith : 0 < s^2-1) (by nlinarith : 0 < (peak t)^2-1)]
  let p := peak t
  have f : (p-t)*(s^2-1)-(s-t)*(p^2-1) = (p-s)*((p+s)*t-p*s-1) := by ring
  apply sub_pos.mp
  rw [f]
  have sq := Real.sq_sqrt (show 0 ≤ t^2-1 by nlinarith)
  rcases lt_or_gt_of_ne hne with h|h
  · have b : p ≤ t+Real.sqrt (t^2-1) := min_le_right _ _
    have k : (p-t)^2 ≤ (Real.sqrt (t^2-1))^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr l.le) (by linarith) 2
    exact mul_pos (sub_pos.mpr h) (by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr l)])
  · have b : p = t+Real.sqrt (t^2-1) := min_eq_right (by
      by_contra! e
      rw [peak,min_eq_left e.le] at h
      linarith)
    have k : (p-t)^2 = t^2-1 := by rw [b,add_sub_cancel_left,sq]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
      (by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr l)])

theorem tail_le_peak {s : ℝ} (ht : 1 < t) (hu : t < Real.sqrt 2) (hs : t < s)
    (hs' : s ≤ Real.sqrt 2) : tail s t ≤ tail (peak t) t := by
  rcases eq_or_ne s (peak t) with h|h
  · rw [h]
  exact (high_tail ht hu hs hs' h).le

theorem high (ab : b ≤ a) (hb : 0 ≤ b) (n : a^2+b^2=1)
    (ht : 1 < t) (hu : t < Real.sqrt 2) :
    let v := volumeAt ![a,b,0,0] t
    0 ≤ v ∧ v ≤ tail (peak t) t ∧ (v=0 ↔ a+b ≤ t) ∧
      (v = tail (peak t) t ↔ a+b = peak t) := by
  dsimp only
  have l := (peak_spec ht hu).1
  have p : 0 < tail (peak t) t := div_pos (sub_pos.mpr l) (by nlinarith)
  have ub : a+b ≤ Real.sqrt 2 := by nlinarith [rt,rt1]
  rw [formula ab hb n (by linarith), ite_eq_right (by nlinarith : ¬ t ≤ a-b)]
  rcases le_or_gt (a+b) t with h|h
  · rw [max_eq_right (by linarith : a+b-t ≤ 0),zero_div]
    exact ⟨le_rfl,p.le,iff_of_true rfl h,iff_of_false p.ne (h.trans_lt l).ne⟩
  rw [max_eq_left (by linarith : 0 ≤ a+b-t)]
  change 0 ≤ tail (a+b) t ∧ _
  have q : 0 < tail (a+b) t := div_pos (sub_pos.mpr h) (by nlinarith)
  refine ⟨q.le,?_,iff_of_false q.ne' h.not_ge,?_⟩
  · by_cases e : a+b=peak t
    · change tail (a+b) t ≤ _
      rw [e]
    exact (high_tail ht hu h ub e).le
  · exact ⟨fun e => by_contra fun ne => (high_tail ht hu h ub ne).ne e,
      fun e => congrArg (fun s => tail s t) e⟩

theorem beyond (ab : b ≤ a) (hb : 0 ≤ b) (n : a^2+b^2=1)
    (ht : Real.sqrt 2 ≤ t) : volumeAt ![a,b,0,0] t = 0 := by
  rw [formula ab hb n (by linarith [rt1]),ite_eq_right (by nlinarith [rt1] : ¬ t ≤ a-b),
    max_eq_right (by nlinarith [rt,rt1] : a+b-t ≤ 0),zero_div]

/-- A pair is determined by its sum and difference. The same construction
realises the low-offset kink and the high-offset stationary point. -/
private theorem realise {s d : ℝ} (hd : 0 ≤ d) (hs : d ≤ s) (n : s^2+d^2=2) :
    ∃ a b : ℝ, b ≤ a ∧ 0 ≤ b ∧ a^2+b^2=1 ∧ a+b=s ∧ a-b=d :=
  ⟨(s+d)/2,(s-d)/2,by linarith,by linarith,by nlinarith,by ring,by ring⟩

def attained (t v : ℝ) :=
  ∃ a b : ℝ, b ≤ a ∧ 0 ≤ b ∧ a^2+b^2=1 ∧ volumeAt ![a,b,0,0] t = v

theorem low_attained (ht : 0 ≤ t) (hu : t ≤ 1) :
    attained t (min 1 (Real.sqrt 2-t)) ∧ attained t (2/(Real.sqrt (2-t^2)+t)) := by
  constructor
  · rcases le_total 1 (Real.sqrt 2-t) with h|h
    · exact ⟨1,0,zero_le_one,le_rfl,by norm_num,
        (low zero_le_one le_rfl (by norm_num) ht hu).2.2.1.mpr (.inl ⟨rfl,h⟩)⟩
    obtain ⟨a,b,ab,hb,n,_,e⟩ := realise (s := Real.sqrt 2) (d := 0)
      le_rfl (Real.sqrt_nonneg _) (by linarith [rt])
    exact ⟨a,b,ab,hb,n,(low ab hb n ht hu).2.2.1.mpr (.inr ⟨sub_eq_zero.mp e,h⟩)⟩
  · have sq := Real.sq_sqrt (show 0 ≤ 2-t^2 by nlinarith)
    obtain ⟨a,b,ab,hb,n,_,e⟩ := realise (s := Real.sqrt (2-t^2)) ht
      (by nlinarith [Real.sqrt_nonneg (2-t^2)]) (by linarith)
    exact ⟨a,b,ab,hb,n,(low ab hb n ht hu).2.2.2.mpr e⟩

theorem high_attained (ht : 1 < t) (hu : t < Real.sqrt 2) :
    attained t 0 ∧ attained t (tail (peak t) t) := by
  refine ⟨⟨1,0,zero_le_one,le_rfl,by norm_num,
    (high zero_le_one le_rfl (by norm_num) ht hu).2.2.1.mpr (by linarith)⟩,?_⟩
  obtain ⟨l,u⟩ := peak_spec ht hu
  have sq := Real.sq_sqrt (show 0 ≤ 2-(peak t)^2 by nlinarith [rt])
  obtain ⟨a,b,ab,hb,n,e,_⟩ := realise (s := peak t) (Real.sqrt_nonneg (2-(peak t)^2))
    (by nlinarith) (by linarith)
  exact ⟨a,b,ab,hb,n,(high ab hb n ht hu).2.2.2.mpr e⟩

#print axioms low
#print axioms high
#print axioms beyond
#print axioms low_attained
#print axioms high_attained
end
end Cube4Maximum.PairSection
