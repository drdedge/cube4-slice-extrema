import Offset

namespace Cube4Maximum
open Filter Topology
set_option maxHeartbeats 1200000

/-- For a smooth pencil h(w)+p·g(w), a common upper bound attained at an
interior p forces both the slope and its derivative to vanish. -/
private theorem flat_pencil {h g : ℝ → ℝ} {d p l u : ℝ}
    (hh : DifferentiableAt ℝ h d) (hg : DifferentiableAt ℝ g d)
    (lo : l < p) (hi : p < u) (eq : h d + p*g d = 0)
    (hl : ∀ᶠ w in 𝓝 d, h w + l*g w ≤ 0)
    (hu : ∀ᶠ w in 𝓝 d, h w + u*g w ≤ 0) :
    g d = 0 ∧ deriv g d = 0 := by
  have z : g d = 0 := by
    rcases lt_trichotomy (g d) 0 with hn|hz|hp
    · linarith [hl.self_of_nhds, mul_neg_of_pos_of_neg (sub_pos.mpr lo) hn]
    · exact hz
    · linarith [hu.self_of_nhds, mul_pos (sub_pos.mpr hi) hp]
  rw [z,mul_zero,add_zero] at eq
  have van (v : ℝ) (hv : ∀ᶠ w in 𝓝 d, h w + v*g w ≤ 0) :
      deriv h d + v*deriv g d = 0 := by
    have mx : IsLocalMax (fun w => h w + v*g w) d := by
      filter_upwards [hv] with w hw
      simpa [z,eq] using hw
    exact mx.hasDerivAt_eq_zero (hh.hasDerivAt.fun_add (hg.hasDerivAt.const_mul v))
  exact ⟨z,(mul_eq_zero.mp (show (u-l)*deriv g d = 0 by
    linarith [van l hl, van u hu])).resolve_left (sub_pos.mpr (lo.trans hi)).ne'⟩

/-- Vary three coordinates while fixing their sum and squared length.
When the residual is affine in their product, scaling the triple against
the fourth coordinate rules out a local maximum at three distinct values.
Negating C, k and F covers minima as well. -/
theorem triple_exclusion (C : ℝ → ℝ → ℝ → ℝ) (k F a b c d : ℝ)
    (hk : k ≠ 0) (ha : a ≤ 1) (ab : b < a) (bc : c < b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2+d^2=1)
    (smooth : ∀ z : ℝ → ℝ, DifferentiableAt ℝ z d →
      DifferentiableAt ℝ (fun w => C (z w*(a+b+c)) ((z w)^2*(a^2+b^2+c^2)) w) d)
    (eq : C (a+b+c) (a^2+b^2+c^2) d + k*(a*b*c) = F*d*(a*b*c))
    (cap : ∃ r : ℝ, 0 < r ∧ ∀ x y z w : ℝ,
      a-r < x → x < a+r → b-r < y → y < b+r →
      c-r < z → z < c+r → d-r < w → w < d+r →
      x^2+y^2+z^2+w^2=1 →
      C (x+y+z) (x^2+y^2+z^2) w + k*(x*y*z) ≤ F*w*(x*y*z)) : False := by
  obtain ⟨r,hr,cap⟩ := cap
  let q := a^2+b^2+c^2
  have hq : 0 < q := by unfold q; nlinarith
  let z (w : ℝ) := Real.sqrt ((1-w^2)/q)
  have h1 : (1-d^2)/q = 1 := by rw [div_eq_one_iff_eq hq.ne']; unfold q; linarith
  have zd : z d = 1 := by simp [z,h1]
  have dz : DifferentiableAt ℝ z d := by
    apply DifferentiableAt.sqrt
    · fun_prop
    · simp [h1]
  let h (w : ℝ) := C (z w*(a+b+c)) ((z w)^2*q) w
  let g (w : ℝ) := (z w)^3*(k-F*w)
  have dg := (dz.hasDerivAt.fun_pow 3).fun_mul
    ((hasDerivAt_id' d).const_mul F |>.const_sub k)
  have bound (x y v : ℝ) (s : x+y+v=a+b+c) (n : x^2+y^2+v^2=q)
      (lx : a-r < x) (ux : x < a+r) (ly : b-r < y) (uy : y < b+r)
      (lv : c-r < v) (uv : v < c+r) :
      ∀ᶠ w in 𝓝 d, h w + x*y*v*g w ≤ 0 := by
    have near (u l r : ℝ) (lo : l < u) (hi : u < r) :
        ∀ᶠ w in 𝓝 d, z w*u ∈ Set.Ioo l r :=
      (dz.continuousAt.mul continuousAt_const) (isOpen_Ioo.mem_nhds (by simpa [zd] using And.intro lo hi))
    have pos : ∀ᶠ w in 𝓝 d, 0 < 1-w^2 :=
      (show ContinuousAt (fun w : ℝ => 1-w^2) d by fun_prop).eventually
        (lt_mem_nhds (show 0 < 1-d^2 by unfold q at hq; linarith))
    filter_upwards [near x _ _ lx ux, near y _ _ ly uy, near v _ _ lv uv,
      Ioo_mem_nhds (show d-r < d by linarith) (show d < d+r by linarith), pos]
      with w hx hy hv hw hp
    have sq : z w ^ 2 * q = 1-w^2 := by
      rw [show z w ^ 2 = _ from Real.sq_sqrt (div_nonneg hp.le hq.le),div_mul_cancel₀ _ hq.ne']
    have N : (z w*x)^2+(z w*y)^2+(z w*v)^2 = z w^2*q := by rw [← n]; ring
    have H := cap _ _ _ _ hx.1 hx.2 hy.1 hy.2 hv.1 hv.2 hw.1 hw.2 (by rw [N,sq]; ring)
    rw [N,← mul_add,← mul_add,s] at H
    unfold h g
    linarith only [H]
  obtain ⟨u,hu,ur,us⟩ := small_step r (a-b) hr (by linarith)
  obtain ⟨x,y,v,s,n,lx,ux,ly,uy,lv,uv,drop⟩ := perturb a b c u ab bc.le hc ha hu us
  have low := bound x y v s n (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨j,hj,jr,js⟩ := small_step r (b-c) hr (by linarith)
  obtain ⟨i,m,o,S,N,li,ui,lm,um,lo,uo,D⟩ := perturb (1-c) (1-b) (1-a) j
    (by linarith) (by linarith) (by linarith) (by linarith) hj (by linarith)
  have high := bound (1-o) (1-m) (1-i) (by linarith) (by unfold q; linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have rise : a*b*c < (1-o)*(1-m)*(1-i) := by
    linarith only [D,N,S,congrArg (fun r : ℝ => r^2) S]
  have E : h d + a*b*c*g d = 0 := by
    simp only [h,g,zd,one_pow,one_mul,q]
    linarith only [eq]
  obtain ⟨g0,g1⟩ := flat_pencil (smooth z dz) dg.differentiableAt drop rise E low high
  simp [zd] at g0
  have vanish := dg.unique ((show DifferentiableAt ℝ g d from dg.differentiableAt).hasDerivAt)
  rw [g1,zd,g0] at vanish
  simp at vanish
  exact hk (by simpa [vanish] using g0)

/-- Chamber 14 admits no strict three-level triple at a local maximum.
The fourth coefficient is unrestricted in the ordering. -/
theorem chamber_top_tie (a b c d t F : ℝ) (ha : a ≤ 1) (ab : b ≤ a)
    (bc : c ≤ b) (hc : 0 ≤ c) (hn : a^2+b^2+c^2+d^2=1)
    (eq : chamber a b c d t = 48*a*b*c*d*F)
    (cap : LocalCap a b c d t F) : a=b ∨ b=c := by
  by_contra! h
  apply triple_exclusion (fun s q w => constantPart s q w t) 24 (48*F) a b c d
    (by norm_num) ha (ab.lt_of_ne h.1.symm) (bc.lt_of_ne h.2.symm) hc hn
  · intro z hz
    unfold constantPart
    fun_prop
  · rw [fixed_triple] at eq
    linarith only [eq]
  · obtain ⟨r,hr,H⟩ := cap
    refine ⟨r,hr,?_⟩
    intro x y z w a1 a2 b1 b2 c1 c2 d1 d2 n
    have h' := H x y z w a1 a2 b1 b2 c1 c2 d1 d2 n
    rw [fixed_triple] at h'
    linarith only [h']

private theorem swap34 (x y z w t : ℝ) :
    chamber x y w z t = chamber x y z w t := by unfold chamber; ring

private theorem swap23 (x y z w t : ℝ) :
    chamber x z y w t = chamber x y z w t := by unfold chamber; ring

/-- The only possible multiplicity patterns at a sorted local maximum
of the smooth Chamber 14 quotient are 3+1, 2+2, 1+3 and 4. -/
theorem chamber_levels (a b c d t F : ℝ) (ha : a ≤ 1) (ab : b ≤ a)
    (bc : c ≤ b) (cd : d ≤ c) (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1)
    (eq : chamber a b c d t = 48*a*b*c*d*F)
    (cap : LocalCap a b c d t F) :
    (a=b ∧ b=c) ∨ (a=b ∧ c=d) ∨ (b=c ∧ c=d) := by
  have abc := chamber_top_tie a b c d t F ha ab bc (hd.trans cd) hn eq cap
  obtain ⟨r,hr,H⟩ := cap
  have abd : a=b ∨ b=d := by
    apply chamber_top_tie a b d c t F ha ab (cd.trans bc) hd (by linarith)
    · rw [swap34, eq]; ring
    · refine ⟨r,hr,?_⟩
      intro x y w z a1 a2 b1 b2 d1 d2 c1 c2 n
      rw [swap34]
      linarith only [H x y z w a1 a2 b1 b2 c1 c2 d1 d2 (by linarith)]
  have acd : a=c ∨ c=d := by
    apply chamber_top_tie a c d b t F ha (bc.trans ab) cd hd (by linarith)
    · rw [swap34,swap23,eq]; ring
    · refine ⟨r,hr,?_⟩
      intro x z w y a1 a2 c1 c2 d1 d2 b1 b2 n
      rw [swap34,swap23]
      linarith only [H x y z w a1 a2 b1 b2 c1 c2 d1 d2 (by linarith)]
  grind

#print axioms chamber_levels
#print axioms triple_exclusion
#print axioms chamber_top_tie
end Cube4Maximum
