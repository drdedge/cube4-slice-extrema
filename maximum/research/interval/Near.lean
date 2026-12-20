import ParamRatio
import Tied
import Geometry

namespace Cube4Maximum
open Filter Topology
set_option maxHeartbeats 1200000

def wins (t u : ℝ) : Prop :=
  unitNormal (optimalNormal u) ∧
  volumeAt (optimalNormal u) t = IntervalA.branchVolume t u ∧
  ∀ x : Vector4, unitNormal x → volumeAt x t ≤ IntervalA.branchVolume t u ∧
    (volumeAt x t = IntervalA.branchVolume t u ↔ orbit x (optimalNormal u))

private theorem ordered_id (t u : ℝ) (ht : 0 < t) (ht' : t < 1 / Real.sqrt 13)
    (peak : ∀ v ∈ Set.Icc (1/2:ℝ) (63/100), v ≠ u →
      IntervalA.branchVolume t v < IntervalA.branchVolume t u)
    (trial : ∃ y ∈ orderedSphere, score t y = IntervalA.branchVolume t u)
    (x : Quad) (hx : x ∈ orderedSphere)
    (hm : ∀ y ∈ orderedSphere, score t y ≤ score t x)
    (hint : interiorRegion t x) :
    score t x = IntervalA.branchVolume t u ∧ pack x = optimalNormal u := by
  have hh := tied_near t ht ht' x hx hm hint
  rcases x with ⟨a,b,c,d⟩
  change a = b ∧ b = c at hh
  obtain ⟨rfl,rfl⟩ := hh
  change 0 < d ∧ a+a-a-d < t ∧ t < -a+a+a+d ∧
    1/2*a < d ∧ d < 63/100*a ∧ _ at hint
  obtain ⟨hd,hl,hr,lo,hi,_⟩ := hint
  obtain ⟨_,_,hda,_,n⟩ := hx
  have ha : 0 < a := hd.trans_le hda
  obtain ⟨hv,he⟩ := ratio_param a d t hd hda n ht hl.le hr.le
  have eu : d/a = u := by
    by_contra ne
    have lt := peak _ ⟨((le_div_iff₀ ha).mpr lo.le),((div_le_iff₀ ha).mpr hi.le)⟩ ne
    obtain ⟨y,hy,ey⟩ := trial
    exact lt.not_ge (ey.symm.le.trans ((hm y hy).trans hv.le))
  rw [eu] at hv he
  refine ⟨hv,?_⟩
  have ed := (div_eq_iff ha.ne').mp eu
  rw [he] at ed
  funext i
  fin_cases i
  · exact he
  · exact he
  · exact he
  · exact ed

theorem maximum_near :
    ∀ᶠ t in 𝓝 (27/100:ℝ), ∃ u : ℝ, 1/2 < u ∧ u < 63/100 ∧
      Q u (IntervalA.branchS t u) = 0 ∧ wins t u := by
  have hh : (27/100:ℝ) < 1 / Real.sqrt 13 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  filter_upwards [interior_near, lt_mem_nhds (by norm_num : (129/500:ℝ) < 27/100),
    gt_mem_nhds hh] with t near hl ht'
  have ht : 0 < t := by linarith
  have ht2 := (lt_div_iff₀ (by positivity)).mp ht'
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have ht1 : t < 1 := by nlinarith [Real.sqrt_nonneg 13]
  have h13 : 13*t^2 < 1 := by
    have h := pow_lt_pow_left₀ ht2 (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow,sq] at h
    linarith
  obtain ⟨u,h1,h2,l,r,q,peak⟩ := IntervalA.branch_peak t hl.le h13
  obtain ⟨a,d,hd,hda,n,e⟩ := attain_param t u ht (by linarith) (by linarith) l r
  have trial : ∃ y ∈ orderedSphere, score t y = IntervalA.branchVolume t u :=
    ⟨(a,a,a,d),⟨le_rfl,le_rfl,hda.le,hd.le,n⟩,e⟩
  obtain ⟨z,hz,mz⟩ := score_attained t ht ht1
  obtain ⟨ez,pz⟩ := ordered_id t u ht ht' peak trial z hz mz (near z hz mz)
  have bound (y : Quad) (hy : y ∈ orderedSphere) : score t y ≤ IntervalA.branchVolume t u :=
    (mz y hy).trans ez.le
  have id (y : Quad) (hy : y ∈ orderedSphere) (ey : score t y = IntervalA.branchVolume t u) :
      pack y = optimalNormal u := by
    have my := fun w hw => (bound w hw).trans ey.ge
    exact (ordered_id t u ht ht' peak trial y hy my (near y hy my)).2
  let v := pack (a,a,a,d)
  have ev : v = optimalNormal u := id _ ⟨le_rfl,le_rfl,hda.le,hd.le,n⟩ e
  have mv : mag v = v := mag_of_sorted v le_rfl le_rfl hda.le hd.le
  have nv : unitNormal v := by
    unfold unitNormal
    rw [Fin.sum_univ_four]
    exact n
  refine ⟨u,h1,h2,q,ev ▸ nv,?_,?_⟩
  · rw [← ev,volumeAt_graph v t nv,mv]
    exact e
  intro x hx
  let y : Quad := (mag x 0,mag x 1,mag x 2,mag x 3)
  obtain ⟨ab,bc,cd,d0⟩ := mag_sorted x
  have hy : y ∈ orderedSphere := ⟨ab,bc,cd,d0,mag_unit x hx⟩
  rw [volumeAt_graph x t hx,orbit_iff,← ev,mv]
  refine ⟨bound y hy,?_,?_⟩
  · intro he
    have eq : pack y = mag x := by funext i; fin_cases i <;> rfl
    exact eq.symm.trans ((id y hy he).trans ev.symm)
  · intro he
    rw [he]
    exact e

#print axioms maximum_near
end Cube4Maximum
