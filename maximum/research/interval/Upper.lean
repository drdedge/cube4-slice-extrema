import Phase
namespace Cube4Maximum.IntervalA
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem upper_value :
    branchVolume (1 / Real.sqrt 13) (1/2) = Real.sqrt 13 / 3 := by
  have e : Real.sqrt (3+(1/2:ℝ)^2) = Real.sqrt 13 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  have es : branchS (1 / Real.sqrt 13) (1/2) = 1/2 := by
    unfold branchS
    rw [e]
    field_simp
  unfold branchVolume
  rw [es,e]
  ring

private theorem upper_negative (u : ℝ) (hu : u ∈ U) (h : 1/2 < u) :
    Q u (branchS (1 / Real.sqrt 13) u) < 0 := by
  have ht : (1 / Real.sqrt 13)^2 = 1/13 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13), one_pow]
  have eq : (branchS (1 / Real.sqrt 13) u)^2 = 1/13*(3+u^2) := by
    unfold branchS
    rw [mul_pow,ht,Real.sq_sqrt (by positivity)]
  have sp : 0 < branchS (1 / Real.sqrt 13) u := by unfold branchS; positivity
  have hs : 1/2 < branchS (1 / Real.sqrt 13) u := by nlinarith
  have hm : branchS (1 / Real.sqrt 13) u ∈ S :=
    ⟨by linarith,by nlinarith [hu.2]⟩
  have half : (1/2:ℝ) ∈ S := by norm_num [S]
  have neg := (anti_s u hu half hm hs).trans (anti_u _ half (by norm_num [U]) hu h)
  exact neg.trans_eq (by norm_num [Q])

-- Compactness upgrades the pointwise strict alternatives at the endpoint
-- to a uniform exclusion of competing roots in a neighbourhood.
theorem upper_endpoint (τ : ℝ) (hτ : 129/500 < τ) (ht : τ < 27/100) (hp : phase τ) :
    ∀ x : Vector4, unitNormal x → volumeAt x (1/Real.sqrt 13) ≤ Real.sqrt 13 / 3 := by
  intro x hx
  let b := 1 / Real.sqrt 13
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = 1/13 := by
    unfold b
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13),one_pow]
  have hτb : τ < b := by nlinarith
  let w : Quad := (mag x 0,mag x 1,mag x 2,mag x 3)
  have hw : w ∈ orderedSphere := by
    obtain ⟨h1,h2,h3,h4⟩ := mag_sorted x
    exact ⟨h1,h2,h3,h4,mag_unit x hx⟩
  rw [volumeAt_graph x _ hx]
  change score b w ≤ _
  by_contra! bad
  have ev : ∀ᶠ t in 𝓝 b, ∀ u ∈ U,
      Q u (branchS t u) = 0 → branchVolume t u < score t w := by
    apply (show IsCompact U from isCompact_Icc).eventually_forall_of_forall_eventually
    intro u hu
    rcases hu.1.eq_or_lt with eq | lt
    · subst u
      have c1 : ContinuousAt (fun z : ℝ × ℝ => branchVolume z.1 z.2) (b,1/2) := by
        unfold branchVolume branchS
        fun_prop (disch := norm_num)
      have c2 : ContinuousAt (fun z : ℝ × ℝ => score z.1 w) (b,1/2) :=
        (score_cont b hb (by nlinarith) w hw).comp (x := (b,1/2))
          (f := fun z : ℝ × ℝ => (z.1,w)) (by fun_prop)
      exact (c1.eventually_lt c2 (upper_value.trans_lt bad)).mono (fun _ hz _ => hz)
    · have cq : ContinuousAt (fun z : ℝ × ℝ => Q z.2 (branchS z.1 z.2)) (b,u) := by
        unfold Q branchS
        fun_prop
      exact (cq.eventually (gt_mem_nhds (upper_negative u hu lt))).mono
        (fun _ hz hz' => False.elim (hz.ne hz'))
  have ev' := ev.filter_mono (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
  have et : ∀ᶠ t in 𝓝[<] b, τ < t := (lt_mem_nhds hτb : ∀ᶠ t in 𝓝 b, τ < t).filter_mono
    nhdsWithin_le_nhds
  obtain ⟨t,h1,h2,h3⟩ := (ev'.and (et.and eventually_mem_nhdsWithin)).exists
  obtain ⟨u,hu,hv,q,_,_,m⟩ := hp.wins_above hτ t h2 h3
  have l := (m x hx).1
  rw [volumeAt_graph x _ hx] at l
  exact (h1 u ⟨hu.le,hv.le⟩ q).not_ge l

#print axioms upper_endpoint
end
end Cube4Maximum.IntervalA
