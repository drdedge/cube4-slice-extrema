import SlabNear

namespace Cube4Maximum.Pair
noncomputable section
set_option maxHeartbeats 1200000

/-- Slab volume on the sloping part of the two-coordinate density,
parametrised by the sum of the two coefficients. -/
def tail (t s : ℝ) := 1 - (s-t)^2 / (2*(s^2-1))

variable {t s u : ℝ}

private theorem compare_tail (ht : 0 < t) (h : t < 1) (hs : 1 < s) (hu : 1 < u)
    (ord : (s < u ∧ u*t ≤ 1) ∨ (u < s ∧ 1 ≤ u*t)) :
    tail t s < tail t u := by
  unfold tail
  rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have id : (s-t)^2*(2*(u^2-1)) - (u-t)^2*(2*(s^2-1)) =
      2*(u-s)*((s-t)*(1-u*t)+(u-t)*(1-s*t)) := by ring
  rw [← sub_pos, id]
  have st := h.trans hs
  have ut := h.trans hu
  rcases ord with ⟨lt,le⟩ | ⟨lt,le⟩
  · have l := (mul_lt_mul_of_pos_right lt ht).trans_le le
    exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr st.le) (sub_nonneg.mpr le))
      (mul_pos (sub_pos.mpr ut) (sub_pos.mpr l)))
  · have l := le.trans_lt (mul_lt_mul_of_pos_right lt ht)
    exact mul_pos_of_neg_of_neg (by linarith) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

def peak (t : ℝ) := min (Real.sqrt 2) (1/t)

private theorem peak_spec (ht : 0 < t) (h : t < 1) :
    1 < peak t ∧ peak t ≤ Real.sqrt 2 ∧ peak t * t ≤ 1 := by
  have hr : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  exact ⟨lt_min hr (by rw [lt_div_iff₀ ht]; linarith),
    min_le_left _ _, (le_div_iff₀ ht).mp (min_le_right _ _)⟩

theorem peak_value (ht : 0 < t) (hu : t < 1) :
    tail t (peak t) =
      if Real.sqrt 2 * t ≤ 1 then Real.sqrt 2 * t - t^2/2 else (1+t^2)/2 := by
  unfold peak tail
  split
  · rename_i h
    rw [min_eq_left ((le_div_iff₀ ht).mpr h), Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · rename_i h
    rw [min_eq_right ((div_le_iff₀ ht).mpr (le_of_not_ge h))]
    have lt : 1 < 1/t := by rw [lt_div_iff₀ ht]; linarith
    have pos : 0 < (1/t)^2-1 := by nlinarith
    rw [sub_eq_iff_eq_add,add_comm,eq_comm,← eq_sub_iff_add_eq,div_eq_iff (by positivity)]
    field_simp
    ring

private theorem upper (ht : 0 < t) (h : t < 1) (hs : 1 < s) (hr : s ≤ Real.sqrt 2)
    (ne : s ≠ peak t) : tail t s < tail t (peak t) := by
  obtain ⟨hp,_,le⟩ := peak_spec ht h
  apply compare_tail ht h hs hp
  rcases ne.lt_or_gt with l | l
  · exact .inl ⟨l,le⟩
  · have lt := (min_lt_iff.mp l).resolve_left (not_lt.mpr hr)
    right
    refine ⟨l,?_⟩
    rw [peak,min_eq_right (lt.le.trans hr)]
    exact (div_le_iff₀ ht).mp le_rfl

private theorem boundary (ht : 0 < t) {z : ℝ} (zp : 1 < z) (zz : z^2 = 2-t^2) :
    tail t z = 2*t/(z+t) := by
  unfold tail
  rw [sub_eq_iff_eq_add, add_comm, eq_comm, ← eq_sub_iff_add_eq, div_eq_iff (by nlinarith)]
  field_simp [show 0 < z+t by linarith]
  linear_combination (t-z)*zz

private theorem lower (ht : 0 < t) (h : t < 1)
    (hz : Real.sqrt (2-t^2) ≤ s) (hr : s < Real.sqrt 2) :
    min t (tail t (Real.sqrt 2)) < tail t s := by
  let z := Real.sqrt (2-t^2)
  have zz : z^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
  have zp : 1 < z := by nlinarith [show 0 ≤ z by unfold z; positivity]
  have hs := zp.trans_le hz
  rcases le_total (s*t) 1 with le | le
  · have ez := boundary ht zp zz
    have l : t < tail t z := by
      rw [ez,lt_div_iff₀ (by linarith)]
      have l : z+t < 2 := by nlinarith [sq_pos_of_ne_zero (show z-t ≠ 0 by linarith)]
      nlinarith
    apply lt_of_le_of_lt (min_le_left _ _)
    rcases hz.eq_or_lt with eq | lt
    · exact eq ▸ l
    · exact l.trans (compare_tail ht h zp hs (.inl ⟨lt,le⟩))
  · exact lt_of_le_of_lt (min_le_right _ _)
      (compare_tail ht h (hs.trans hr) hs (.inr ⟨hr,le⟩))

private theorem plateau_upper {a b : ℝ} (ht : 0 < t) (h : t < 1)
    (hn : a^2+b^2 = 1) (hb : 0 ≤ b) (htb : t ≤ a-b) : t/a < tail t (peak t) := by
  let z := Real.sqrt (2-t^2)
  have zz : z^2 = 2-t^2 := Real.sq_sqrt (by nlinarith)
  have zp : 1 < z := by nlinarith [show 0 ≤ z by unfold z; positivity]
  have zr : z < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have zt : z*t < 1 := by nlinarith [sq_pos_of_ne_zero (show z-t ≠ 0 by linarith)]
  have lt : z < peak t := lt_min zr ((lt_div_iff₀ ht).mpr zt)
  apply lt_of_le_of_lt _ (upper ht h zp zr.le lt.ne)
  rw [boundary ht zp zz, div_le_div_iff₀ (by linarith) (by linarith)]
  have le : z ≤ 2*a-t := by
    nlinarith [mul_nonneg (show 0 ≤ a-b-t by linarith) (show 0 ≤ a+b-t by linarith)]
  nlinarith

theorem diagonal (t : ℝ) : tail t (Real.sqrt 2) = Real.sqrt 2*t-t^2/2 := by
  unfold tail
  rw [Real.sq_sqrt (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem bounds {a b w : ℝ} (ht : 0 < t) (hu : t < 1) (hab : b ≤ a)
    (hb : 0 ≤ b) (hn : a^2+b^2 = 1)
    (flat : t ≤ a-b → w = t/a) (slope : a-b < t → w = tail t (a+b)) :
    min t (tail t (Real.sqrt 2)) ≤ w ∧ w ≤ tail t (peak t) ∧
    (w = min t (tail t (Real.sqrt 2)) ↔
      (b = 0 ∧ t ≤ tail t (Real.sqrt 2)) ∨ (a = b ∧ tail t (Real.sqrt 2) ≤ t)) ∧
    (w = tail t (peak t) ↔ a+b = peak t) := by
  have ha : 0 < a := by nlinarith
  rcases le_or_gt t (a-b) with l | l
  · rw [flat l]
    have up := plateau_upper ht hu hn hb l
    have ne : a+b ≠ peak t := by
      intro eq
      have p := (peak_spec ht hu).1
      rw [← eq] at p
      have lt : (a+b)*t < 1 := by nlinarith
      have r : a+b < Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      exact (show a+b < peak t from lt_min r ((lt_div_iff₀ ht).mpr lt)).ne eq
    have low : t ≤ t/a := by rw [le_div_iff₀ ha]; nlinarith [show a ≤ 1 by nlinarith]
    refine ⟨(min_le_left _ _).trans low,up.le,?_,iff_of_false up.ne ne⟩
    have iff : t/a = t ↔ b = 0 := by
      rw [div_eq_iff ha.ne']
      constructor
      · intro e
        have : a = 1 := by nlinarith
        nlinarith
      · intro e
        rw [show a = 1 by nlinarith,mul_one]
    have ab : a ≠ b := by linarith
    grind
  · rw [slope l]
    have hs : 1 < a+b := by nlinarith [mul_pos ha (show 0 < b by nlinarith)]
    have r : a+b ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg (2:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have ne : b ≠ 0 := by nlinarith
    have low : Real.sqrt (2-t^2) ≤ a+b := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    have high : tail t (a+b) ≤ tail t (peak t) ∧
        (tail t (a+b) = tail t (peak t) ↔ a+b = peak t) := by
      by_cases eq : a+b = peak t
      · simp [eq]
      · have lt := upper ht hu hs r eq
        exact ⟨lt.le,iff_of_false lt.ne eq⟩
    refine ⟨?_,high.1,?_,high.2⟩
    · rcases r.eq_or_lt with e | lt
      · rw [e]; exact min_le_right _ _
      · exact (lower ht hu low lt).le
    · rcases r.eq_or_lt with e | lt
      · have ab : a = b := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        rw [e]
        grind
      · have ab : a ≠ b := by
          intro ex
          nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        have := lower ht hu low lt
        grind

/-- Sharp bounds for every sorted unit normal of support at most two.
The sum determines the pair uniquely, since (a-b)² = 2 - (a+b)². -/
theorem envelope (a b t : ℝ) (hab : b ≤ a) (hb : 0 ≤ b) (hn : a^2+b^2 = 1)
    (ht : 0 < t) (hu : t < 1) :
    let w := slabAt ![a,b,0,0] t
    let diag := Real.sqrt 2*t-t^2/2
    min t diag ≤ w ∧ w ≤ tail t (peak t) ∧
    (w = min t diag ↔ (b = 0 ∧ t ≤ diag) ∨ (a = b ∧ diag ≤ t)) ∧
    (w = tail t (peak t) ↔ a+b = peak t) := by
  dsimp only
  rw [← diagonal]
  have n : a^2+b^2+(0:ℝ)^2+0^2 = 1 := by simpa using hn
  apply bounds ht hu hab hb hn
  · intro l
    exact slab_plateau a b 0 0 t hab hb le_rfl le_rfl n ht.le (by linarith)
  · intro l
    have p : 0 < b := by nlinarith
    rw [slab_chamber a b 0 0 t hab hb le_rfl le_rfl n p (by linarith)
      (by nlinarith [mul_nonneg (hb.trans hab) hb])]
    unfold tail
    rw [show 2*((a+b)^2-1) = 4*a*b by nlinarith]
    norm_num

theorem sum_injective {a b c d : ℝ} (ab : b ≤ a) (cd : d ≤ c)
    (n : a^2+b^2 = 1) (m : c^2+d^2 = 1) (e : a+b = c+d) : a = c ∧ b = d := by
  have h : (a-b)^2 = (c-d)^2 := by nlinarith [congrArg (· ^ 2) e]
  have : a-b = c-d := by
    simpa [Real.sqrt_sq (sub_nonneg.mpr ab), Real.sqrt_sq (sub_nonneg.mpr cd)]
      using congrArg Real.sqrt h
  constructor <;> linarith

theorem maximum_attained (ht : 0 < t) (hu : t < 1) :
    ∃ a b : ℝ, b ≤ a ∧ 0 ≤ b ∧ a^2+b^2 = 1 ∧
      slabAt ![a,b,0,0] t = tail t (peak t) := by
  obtain ⟨p,r,_⟩ := peak_spec ht hu
  let d := Real.sqrt (2-peak t^2)
  have dd : d^2 = 2-peak t^2 :=
    Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  have dp : 0 ≤ d := Real.sqrt_nonneg _
  let a := (peak t+d)/2
  let b := (peak t-d)/2
  have ab : b ≤ a := by unfold a b; linarith
  have b0 : 0 ≤ b := by unfold b; nlinarith
  have n : a^2+b^2 = 1 := by unfold a b; nlinarith
  exact ⟨a,b,ab,b0,n,(envelope a b t ab b0 n ht hu).2.2.2.mpr (by unfold a b; ring)⟩

theorem minimum_attained (ht : 0 < t) (hu : t < 1) :
    ∃ a b : ℝ, b ≤ a ∧ 0 ≤ b ∧ a^2+b^2 = 1 ∧
      slabAt ![a,b,0,0] t = min t (Real.sqrt 2*t-t^2/2) := by
  rcases le_total t (Real.sqrt 2*t-t^2/2) with l | l
  · exact ⟨1,0,zero_le_one,le_rfl,by norm_num,
      (envelope 1 0 t zero_le_one le_rfl (by norm_num) ht hu).2.2.1.mpr (.inl ⟨rfl,l⟩)⟩
  · let a := Real.sqrt 2/2
    have n : a^2+a^2 = 1 := by unfold a; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have p : 0 ≤ a := by unfold a; positivity
    exact ⟨a,a,le_rfl,p,n,(envelope a a t le_rfl p n ht hu).2.2.1.mpr (.inr ⟨rfl,l⟩)⟩

#print axioms envelope
#print axioms maximum_attained
#print axioms minimum_attained
end
end Cube4Maximum.Pair
