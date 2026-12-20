import Joint
import Volume
namespace Cube4Maximum
noncomputable section
open Filter Topology
set_option maxHeartbeats 1000000

def orderedSphere : Set Quad := {x |
  x.2.1 ≤ x.1 ∧ x.2.2.1 ≤ x.2.1 ∧ x.2.2.2 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^2 = 1}

def score (t : ℝ) (x : Quad) := graphAt x.1 x.2.1 x.2.2.1 x.2.2.2 t

set_option maxHeartbeats 1000000 in
theorem ordered_compact : IsCompact orderedSphere := by
  have hc : IsClosed orderedSphere := by
    unfold orderedSphere
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | apply isClosed_eq | fun_prop
  refine (isCompact_Icc (a := ((0,0,0,0) : Quad)) (b := (1,1,1,1))).of_isClosed_subset hc ?_
  rintro ⟨a,b,c,d⟩ ⟨hab,hbc,hcd,hd,hn⟩
  have ha : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  exact ⟨⟨by linarith,by linarith,by linarith,hd⟩,ha,by linarith,by linarith,by linarith⟩

theorem score_cont (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (x : Quad) (hx : x ∈ orderedSphere) :
    ContinuousAt (fun z : ℝ × Quad => score z.1 z.2) (t,x) := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨hab,hbc,hcd,hd,hn⟩ := hx
  exact (graphAt_joint a b c d t hab hbc hcd hd hn ht ht1).comp (f := Prod.swap) (x := (t,(a,b,c,d)))
    (continuous_swap.continuousAt (x := (t,(a,b,c,d))))

theorem score_attained (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ x ∈ orderedSphere, ∀ y ∈ orderedSphere, score t y ≤ score t x := by
  have hs : orderedSphere.Nonempty := ⟨(1,0,0,0),by norm_num [orderedSphere]⟩
  have hc : ContinuousOn (score t) orderedSphere := by
    intro x hx
    exact ((score_cont t ht ht1 x hx).comp (f := fun y => (t,y))
      (by fun_prop : ContinuousAt (fun y => (t,y)) x)).continuousWithinAt
  obtain ⟨x,hx,h⟩ := ordered_compact.exists_isMaxOn hs hc
  exact ⟨x,hx,fun _ hy => h hy⟩

-- A point that loses at the central parameter still loses locally to
-- the same competitor. Compactness makes these local comparisons uniform.
theorem concentrate (P : ℝ → Quad → Prop)
    (hp : ∀ x ∈ orderedSphere, (∀ y ∈ orderedSphere, score (27/100) y ≤ score (27/100) x) →
      ∀ᶠ z : ℝ × Quad in 𝓝 ((27/100:ℝ),x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (27/100 : ℝ), ∀ x ∈ orderedSphere,
      (∀ y ∈ orderedSphere, score t y ≤ score t x) → P t x := by
  apply ordered_compact.eventually_forall_of_forall_eventually
  intro x hx
  by_cases h : ∀ y ∈ orderedSphere, score (27/100) y ≤ score (27/100) x
  · exact (hp x hx h).mono (fun _ hz _ => hz)
  push Not at h
  obtain ⟨y,hy,hlt⟩ := h
  have hc := score_cont (27/100) (by norm_num) (by norm_num)
  have cy : ContinuousAt (fun z : ℝ × Quad => score z.1 y) ((27/100:ℝ),x) :=
    (hc y hy).comp (x := ((27/100:ℝ),x)) (f := fun z : ℝ × Quad => (z.1,y)) (by fun_prop)
  filter_upwards [(hc x hx).eventually_lt cy hlt] with z hz hm
  exact False.elim (hz.not_ge (hm y hy))


def interiorRegion (t : ℝ) (x : Quad) : Prop :=
  0 < x.2.2.2 ∧ x.1+x.2.1-x.2.2.1-x.2.2.2 < t ∧ t < -x.1+x.2.1+x.2.2.1+x.2.2.2 ∧
  1/2*x.1 < x.2.2.2 ∧ x.2.2.2 < 63/100*x.1 ∧ Real.sqrt 13 < 3*score t x

theorem fixed_score (a b c d : ℝ) (ha : 0 < a) (hn : a^2+b^2+c^2+d^2=1) :
    score (27/100) (a,b,c,d) = chartVolume a b c d := by
  rw [chart_graph a b c d ha hn]
  exact graphAt_fixed a b c d

theorem central_interior (x : Quad) (hx : x ∈ orderedSphere)
    (hm : ∀ y ∈ orderedSphere, score (27/100) y ≤ score (27/100) x) :
    interiorRegion (27/100) x := by
  obtain ⟨a,b,c,d⟩ := x
  change b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d ∧ a^2+b^2+c^2+d^2=1 at hx
  obtain ⟨hab,hbc,hcd,hd,hn⟩ := hx
  have ha : 0 < a := by nlinarith
  have hcmp (A D : ℝ) (p : 0 < D) (q : D < A) (n : A^2+A^2+A^2+D^2=1) :
      chartVolume A A A D ≤ chartVolume a b c d := by
    rw [← fixed_score a b c d ha hn, ← fixed_score A A A D (p.trans q) n]
    exact hm _ ⟨le_rfl,le_rfl,q.le,p.le,n⟩
  have hi : 120778/100000 < chartVolume a b c d := by
    obtain ⟨v,v1,v2,_,h,_⟩ := branch_peak
    obtain ⟨A,D,p,q,n,l,r,e⟩ := peak_normal v v1 v2
    have pos := p.trans q
    apply lt_of_lt_of_le _ (hcmp A D p q n)
    rw [chart_signed A A A D pos pos pos p n,
      signed_closed A A A D le_rfl le_rfl q.le p.le l.le r.le,e,
      mul_div_cancel_left₀ _ (by positivity)]
    exact h
  obtain ⟨u,u1,u2,_,⟨A,D,p,q,n,e⟩,bound⟩ := ordered_volume
  obtain ⟨le,unique⟩ := bound a b c d hab hbc hcd hd hn
  obtain ⟨_,_,_,ed⟩ := unique (le.antisymm (e ▸ hcmp A D p q n))
  have lo : 1/2*a < d := by rw [ed]; exact mul_lt_mul_of_pos_right (by linarith) ha
  have up : d < 63/100*a := by rw [ed]; exact mul_lt_mul_of_pos_right (by linarith) ha
  have pd : 0 < d := by linarith
  have hs := hi
  rw [chart_signed _ _ _ _ ha (by linarith) (by linarith) pd hn] at hs
  obtain ⟨l,r⟩ := exclusion a b c d hab hbc hcd pd hn hs
  refine ⟨pd,l,r,lo,up,?_⟩
  rw [fixed_score a b c d ha hn]
  have : Real.sqrt 13 < 3623/1000 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  linarith

theorem interior_near : ∀ᶠ t in 𝓝 (27/100 : ℝ), ∀ x ∈ orderedSphere,
    (∀ y ∈ orderedSphere, score t y ≤ score t x) → interiorRegion t x := by
  apply concentrate
  intro x hx hm
  obtain ⟨d,l,r,lo,up,h⟩ := central_interior x hx hm
  have sc := score_cont (27/100) (by norm_num) (by norm_num) x hx
  unfold interiorRegion
  simp only [eventually_and]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply ContinuousAt.eventually_lt
    · fun_prop
    · fun_prop
    · assumption

#print axioms interior_near
end
end Cube4Maximum
