import Peak

namespace Cube4Maximum
noncomputable section

abbrev Quad := ℝ × ℝ × ℝ × ℝ
abbrev Triple := ℝ × ℝ × ℝ

def chart (a b c d x y z : ℝ) : Quad :=
  ((27/100-b*x-c*y-d*z)/(2*a), x/2,y/2,z/2)

def plane (a b c d : ℝ) : Set Quad :=
  {p | a*p.1 + b*p.2.1 + c*p.2.2.1 + d*p.2.2.2 = 27/200}

def inCube (p : Quad) : Prop :=
  |p.1| ≤ 1/2 ∧ |p.2.1| ≤ 1/2 ∧ |p.2.2.1| ≤ 1/2 ∧ |p.2.2.2| ≤ 1/2

theorem chart_bijective (a b c d : ℝ) (ha : 0 < a) :
    Set.BijOn (fun p : Triple => chart a b c d p.1 p.2.1 p.2.2) Set.univ (plane a b c d) := by
  constructor
  · rintro ⟨x,y,z⟩ _
    simp only [plane, Set.mem_ofPred_eq, chart]
    field_simp
    ring
  constructor
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ h
    simp only [chart, Prod.mk.injEq] at h
    exact Prod.ext (by dsimp; linarith) (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
  · rintro ⟨w,x,y,z⟩ h
    change a*w+b*x+c*y+d*z = 27/200 at h
    refine ⟨(2*x,2*y,2*z), Set.mem_univ _, ?_⟩
    simp only [chart, Prod.mk.injEq]
    refine ⟨?_, by ring, by ring, by ring⟩
    field_simp
    linarith

theorem chart_cube (a b c d x y z : ℝ) (ha : 0 < a) :
    inCube (chart a b c d x y z) ↔
      |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ |(-27/100+d*z+c*y)+b*x| ≤ a := by
  simp only [inCube, chart, abs_le, le_div_iff₀ (show 0 < 2*a by positivity),
    div_le_iff₀ (show 0 < 2*a by positivity)]
  constructor <;> intro h <;> repeat' first | apply And.intro | linarith

theorem chart_affine (a b c d x y z : ℝ) :
    chart a b c d x y z = chart a b c d 0 0 0 +
      x • ((-b/(2*a),1/2,0,0) : Quad) +
      y • ((-c/(2*a),0,1/2,0) : Quad) +
      z • ((-d/(2*a),0,0,1/2) : Quad) := by
  ext <;> simp [chart, div_eq_mul_inv]
  ring

def dotQuad (u v : Quad) : ℝ :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2.1*v.2.2.1 + u.2.2.2*v.2.2.2

def gramDet (u v w : Quad) : ℝ :=
  dotQuad u u * (dotQuad v v * dotQuad w w - dotQuad v w * dotQuad w v)
  - dotQuad u v * (dotQuad v u * dotQuad w w - dotQuad v w * dotQuad w u)
  + dotQuad u w * (dotQuad v u * dotQuad w v - dotQuad v v * dotQuad w u)

def chartJac (a b c d : ℝ) : ℝ :=
  Real.sqrt (gramDet (-b/(2*a),1/2,0,0) (-c/(2*a),0,1/2,0) (-d/(2*a),0,0,1/2))

theorem chartJac_eq (a b c d : ℝ) (ha : 0 < a) (hn : a^2+b^2+c^2+d^2=1) :
    chartJac a b c d = 1/(8*a) := by
  unfold chartJac
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  simp only [gramDet, dotQuad, zero_mul, mul_zero, add_zero]
  field_simp
  ring_nf
  linarith only [congrArg (fun t => a^4*t) hn]

#print axioms chart_bijective
#print axioms chart_cube
#print axioms chartJac_eq
end
end Cube4Maximum
