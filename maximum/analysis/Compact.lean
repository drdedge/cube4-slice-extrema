import Peak

namespace Cube4Maximum
noncomputable section

def Closed14 (a b c d : ℝ) : Prop :=
  b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d ∧ a^2+b^2+c^2+d^2 = 1 ∧
    a+b-c-d ≤ 27/100 ∧ 27/100 ≤ -a+b+c+d

def ratio (a b c d : ℝ) := chamber a b c d (27/100)/(48*a*b*c*d)

theorem Closed14.pos {a b c d : ℝ} (h : Closed14 a b c d) : 0 < d := by
  obtain ⟨hab,hbc,hcd,hd,hn,hl,_⟩ := h
  by_contra! he
  have small (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ a) : x^2 ≤ (27/100:ℝ)^2 :=
    pow_le_pow_left₀ hx (by linarith) 2
  linarith [small a (by linarith) le_rfl, small b (by linarith) hab,
    small c (by linarith) (by linarith), small d hd (by linarith)]

set_option maxHeartbeats 1000000 in
theorem chamber_max : ∃ a b c d : ℝ, Closed14 a b c d ∧
    ∀ A B C D : ℝ, Closed14 A B C D → ratio A B C D ≤ ratio a b c d := by
  let S := {x : ℝ × ℝ × ℝ × ℝ | Closed14 x.1 x.2.1 x.2.2.1 x.2.2.2}
  have hc : IsClosed S := by
    unfold S Closed14
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | apply isClosed_eq | fun_prop
  have hk : IsCompact S := by
    refine (isCompact_Icc (a := ((0,0,0,0) : ℝ × ℝ × ℝ × ℝ))
      (b := (1,1,1,1))).of_isClosed_subset hc ?_
    rintro ⟨a,b,c,d⟩ ⟨hab,hbc,hcd,hd,hn,_,_⟩
    have ha : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact ⟨⟨by linarith,by linarith,by linarith,hd⟩,ha,by linarith,by linarith,by linarith⟩
  have hs : S.Nonempty := by
    obtain ⟨u,h1,h2,_⟩ := branch_peak
    obtain ⟨a,d,hd,ha,hn,hl,hr,_⟩ := peak_normal u h1 h2
    exact ⟨(a,a,a,d),le_rfl,le_rfl,ha.le,hd.le,hn,hl.le,hr.le⟩
  have hf : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => ratio x.1 x.2.1 x.2.2.1 x.2.2.2) S := by
    have num : Continuous (fun x : ℝ × ℝ × ℝ × ℝ =>
        chamber x.1 x.2.1 x.2.2.1 x.2.2.2 (27/100)) := by
      unfold chamber
      fun_prop
    have den : Continuous (fun x : ℝ × ℝ × ℝ × ℝ =>
        48*x.1*x.2.1*x.2.2.1*x.2.2.2) := by fun_prop
    refine num.continuousOn.div den.continuousOn ?_
    rintro ⟨a,b,c,d⟩ (h : Closed14 a b c d)
    have hd := h.pos
    have hc' := hd.trans_le h.2.2.1
    have hb := hc'.trans_le h.2.1
    have ha := hb.trans_le h.1
    change 48*a*b*c*d ≠ 0
    positivity
  obtain ⟨⟨a,b,c,d⟩,hx,hm⟩ := hk.exists_isMaxOn hs hf
  exact ⟨a,b,c,d,hx,fun A B C D h => hm (a := (A,B,C,D)) h⟩

#print axioms Closed14.pos
#print axioms chamber_max
end
end Cube4Maximum
