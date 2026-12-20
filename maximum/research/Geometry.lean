import Offset
namespace Cube4Maximum
noncomputable section

def chartAt (a b c d t x y z : ℝ) : Quad :=
  ((t-b*x-c*y-d*z)/(2*a), x/2,y/2,z/2)

def planeAt (a b c d t : ℝ) : Set Quad :=
  {p | a*p.1 + b*p.2.1 + c*p.2.2.1 + d*p.2.2.2 = t/2}

theorem chartAt_bijective (a b c d t : ℝ) (ha : 0 < a) :
    Set.BijOn (fun p : Triple => chartAt a b c d t p.1 p.2.1 p.2.2) Set.univ (planeAt a b c d t) := by
  constructor
  · rintro ⟨x,y,z⟩ _
    simp only [planeAt, Set.mem_ofPred_eq, chartAt]
    field_simp
    ring
  constructor
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ h
    simp only [chartAt, Prod.mk.injEq] at h
    exact Prod.ext (by dsimp; linarith) (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
  · rintro ⟨w,x,y,z⟩ h
    change a*w+b*x+c*y+d*z = t/2 at h
    refine ⟨(2*x,2*y,2*z), Set.mem_univ _, ?_⟩
    simp only [chartAt, Prod.mk.injEq]
    refine ⟨?_, by ring, by ring, by ring⟩
    field_simp
    linarith

theorem chartAt_cube (a b c d t x y z : ℝ) (ha : 0 < a) :
    inCube (chartAt a b c d t x y z) ↔
      |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ |(-t+d*z+c*y)+b*x| ≤ a := by
  simp only [inCube, chartAt, abs_le, le_div_iff₀ (show 0 < 2*a by positivity),
    div_le_iff₀ (show 0 < 2*a by positivity)]
  constructor <;> intro h <;> repeat' first | apply And.intro | linarith

theorem chartAt_affine (a b c d t x y z : ℝ) :
    chartAt a b c d t x y z = chartAt a b c d t 0 0 0 +
      x • ((-b/(2*a),1/2,0,0) : Quad) +
      y • ((-c/(2*a),0,1/2,0) : Quad) +
      z • ((-d/(2*a),0,0,1/2) : Quad) := by
  ext <;> simp [chartAt, div_eq_mul_inv]
  ring

private theorem pivot_pos (x : Vector4) (hx : unitNormal x) : 0 < mag x 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := mag_sorted x
    by_contra! h
    have hu := mag_unit x hx
    rw [show mag x 0 = 0 by linarith, show mag x 1 = 0 by linarith,
        show mag x 2 = 0 by linarith, show mag x 3 = 0 by linarith] at hu
    norm_num at hu

def sliceChartAt (x : Vector4) (t : ℝ) (p : Triple) :=
  (align x).symm (pack (chartAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) t p.1 p.2.1 p.2.2))

-- Translation leaves all chart displacements, hence every Gram entry, unchanged.
theorem sliceChartAt_displacement (x : Vector4) (s t : ℝ) (p q : Triple) :
    sliceChartAt x s p - sliceChartAt x s q =
      sliceChartAt x t p - sliceChartAt x t q := by
  unfold sliceChartAt
  rw [← map_sub, ← map_sub, ← map_sub, ← map_sub]
  apply congrArg (align x).symm
  apply congrArg pack
  ext <;> simp [chartAt, div_eq_mul_inv]
  ring

theorem sliceChartAt_cube (x : Vector4) (t : ℝ) (p : Triple) :
    (∀ i, |sliceChartAt x t p i| ≤ 1/2) ↔
    inCube (chartAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) t p.1 p.2.1 p.2.2) := by
  rw [← align_cube x]
  unfold sliceChartAt
  rw [LinearEquiv.apply_symm_apply]
  generalize chartAt _ _ _ _ _ _ _ _ = q
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem sliceChartAt_bijective (x : Vector4) (t : ℝ) (hx : unitNormal x) :
    Set.BijOn (sliceChartAt x t) Set.univ {y | ∑ i, x i*y i = t/2} := by
  have ha := pivot_pos x hx
  let L := pack.trans (align x).symm
  have he (q : Quad) : ∑ i, x i * L q i =
      mag x 0*q.1 + mag x 1*q.2.1 + mag x 2*q.2.2.1 + mag x 3*q.2.2.2 := by
    rw [← align_dot x, align_normal]
    simp only [L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Fin.sum_univ_four]
    rfl
  have hl : Set.BijOn L (planeAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) t)
      {y | ∑ i, x i*y i = t/2} := by
    refine ⟨fun p hp => (he p).trans hp, L.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨p,rfl⟩ := L.surjective y
    exact ⟨p,(he p).symm.trans hy,rfl⟩
  exact hl.comp (chartAt_bijective _ _ _ _ t ha)

open scoped Classical in
def volumeAt (x : Vector4) (t : ℝ) : ℝ :=
  chartJac (mag x 0) (mag x 1) (mag x 2) (mag x 3) *
    (∫ z in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, ∫ w in (-1:ℝ)..1,
      if ∀ i, |sliceChartAt x t (w,y,z) i| ≤ 1/2 then (1:ℝ) else 0)

theorem volumeAt_fixed (x : Vector4) : volumeAt x (27/100) = sliceVolume x := by
  rfl

theorem volumeAt_graph (x : Vector4) (t : ℝ) (hx : unitNormal x) :
    volumeAt x t = graphAt (mag x 0) (mag x 1) (mag x 2) (mag x 3) t := by
  classical
  have ha := pivot_pos x hx
  unfold volumeAt graphAt width
  rw [chartJac_eq _ _ _ _ ha (mag_unit x hx),one_div,inv_mul_eq_div]
  apply congrArg (fun v : ℝ => v / (8*mag x 0))
  apply intervalIntegral.integral_congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro y hy
  apply intervalIntegral.integral_congr
  intro w hw
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hw hy hz
  apply if_congr _ rfl rfl
  rw [sliceChartAt_cube x t (w,y,z),chartAt_cube _ _ _ _ _ _ _ _ ha]
  simp only [abs_le.mpr hw,abs_le.mpr hy,abs_le.mpr hz,true_and]

#print axioms sliceChartAt_bijective
#print axioms chartAt_affine
#print axioms sliceChartAt_displacement
#print axioms volumeAt_graph
#print axioms volumeAt_fixed
end
end Cube4Maximum
