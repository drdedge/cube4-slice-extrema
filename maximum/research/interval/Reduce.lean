import Exterior
import Plateau
import Tied
import Trial
import ParamRatio

namespace Cube4Maximum
set_option maxHeartbeats 1200000

theorem reduce_of_exterior (t : ℝ) (hl : 129/500 ≤ t) (hu : 13*t^2 < 1)
    (outside : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 ≤ d →
      a^2+b^2+c^2+d^2=1 → ¬(a+b-c-d < t ∧ t < -a+b+c+d) →
        t*graphAt a b c d t ≤ IntervalA.barrier t)
    (x : Quad) (hx : x ∈ orderedSphere) (hm : ∀ y ∈ orderedSphere, score t y ≤ score t x) :
    ∃ v : ℝ, 1/2 < v ∧ v ≤ 1 ∧ score t x = IntervalA.branchVolume t v ∧
      pack x = optimalNormal v := by
  have ht : 0 < t := by linarith
  have ht' : t < 1 / Real.sqrt 13 := by
    rw [lt_div_iff₀ (by positivity)]
    have sq : (t * Real.sqrt 13)^2 < 1 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
      linarith
    nlinarith
  obtain ⟨u,⟨h1,h2⟩,l,r,hb⟩ := IntervalA.trial_bound t hl hu
  obtain ⟨A,D,hD,hDA,n,eval⟩ := attain_param t u ht (by linarith) (by linarith) l r
  have high : IntervalA.barrier t < t*score t x := by
    rw [← eval] at hb
    exact hb.trans_le (mul_le_mul_of_nonneg_left
      (hm (A,A,A,D) ⟨le_rfl,le_rfl,hDA.le,hD.le,n⟩) ht.le)
  obtain ⟨p,q,hpq,hout,vol⟩ := plateau t ht ht'
  have hf : Real.sqrt 13 < 3*score t x := by
    obtain ⟨pq,q0,_,_,n'⟩ := hpq
    have h := outside p q 0 0 pq q0 le_rfl le_rfl n' hout
    rw [vol] at h
    have := lt_of_mul_lt_mul_left (h.trans_lt high) ht.le
    linarith
  rcases x with ⟨a,b,c,d⟩
  change b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d ∧ a^2+b^2+c^2+d^2=1 at hx
  obtain ⟨ab,bc,cd,d0,nx⟩ := hx
  have hi : a+b-c-d < t ∧ t < -a+b+c+d := by
    by_contra h
    exact high.not_ge (outside a b c d ab bc cd d0 nx h)
  obtain ⟨low,up⟩ := hi
  have hd : 0 < d := by linarith
  obtain ⟨rfl,rfl⟩ := tie_of_chamber a b c d t ht ht' ⟨ab,bc,cd,d0,nx⟩ hm hd low up hf
  have ha := hd.trans_le cd
  obtain ⟨hv,he⟩ := ratio_param a d t hd cd nx ht low.le up.le
  have half : 1/2 < d/a := by
    rw [lt_div_iff₀ ha]
    by_contra! h
    have e : d^2 ≤ (a/2)^2 := pow_le_pow_left₀ hd.le (by linarith) 2
    have g : (a/2)^2 < t^2 := pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    linarith
  refine ⟨d/a,half,(div_le_one ha).mpr cd,hv,?_⟩
  have ed : d = d/a*(1/Real.sqrt (3+(d/a)^2)) := by
    exact (div_mul_cancel₀ d ha.ne').symm.trans (congrArg (fun z => d/a*z) he)
  funext i
  fin_cases i
  · exact he
  · exact he
  · exact he
  · exact ed

theorem reduce_max (t : ℝ) (hl : 129/500 ≤ t) (hu : 13*t^2 < 1)
    (x : Quad) (hx : x ∈ orderedSphere) (hm : ∀ y ∈ orderedSphere, score t y ≤ score t x) :
    ∃ v : ℝ, 1/2 < v ∧ v ≤ 1 ∧ score t x = IntervalA.branchVolume t v ∧
      pack x = optimalNormal v :=
  reduce_of_exterior t hl hu (fun a b c d => exterior a b c d t hl hu) x hx hm

#print axioms reduce_max
end Cube4Maximum
