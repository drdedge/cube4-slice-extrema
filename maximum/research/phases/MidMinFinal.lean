import MidMinPositive
import PairSection
import SlabInt
namespace Cube4Maximum
open Filter Topology intervalIntegral MeasureTheory
set_option maxHeartbeats 1400000

private theorem mid_strict (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (hn : a^2+b^2+c^2+d^2=1)
    (ht : Real.sqrt 2-1 < t) (hu : t ≤ 16/25) :
    Real.sqrt 2-t < graphAt a b c d t := by
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 0 < t := by nlinarith [Real.sqrt_nonneg 2]
  have hl : 17 ≤ 100*t^2 := by nlinarith [show 0.414 < t by nlinarith [Real.sqrt_nonneg 2]]
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  by_cases h0 : a < b+c+d+t
  case neg =>
    have e : graphAt a b c d t = 1/a := by
      calc
        _ = (∫ _z in (-1:ℝ)..1, ∫ _y in (-1:ℝ)..1, ∫ _x in (-1:ℝ)..1, (1:ℝ))/(8*a) := by
          unfold graphAt width
          congr 1
          apply integral_congr
          intro z hz
          apply integral_congr
          intro y hy
          apply integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx hy hz
          apply ite_eq_left
          rw [abs_le]
          have bound (w u : ℝ) (hw : 0 ≤ w) (h : u ∈ Set.Icc (-1:ℝ) 1) :
              -w ≤ w*u ∧ w*u ≤ w := by constructor <;> nlinarith [h.1,h.2]
          constructor <;> linarith [bound b x hb.le hx,bound c y hc.le hy,bound d z hd hz]
        _ = _ := by simp only [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring
    rw [e]
    exact lt_of_lt_of_le (by linarith : Real.sqrt 2-t < 1)
      ((le_div_iff₀ ha).mpr (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]))
  let S (e : ℝ) := a^2+b^2+c^2+(max d e)^2
  let z (e : ℝ) := t*Real.sqrt (S e)
  let f (e : ℝ) := graphAt a b c (max d e) (z e)
  have cf : Continuous f := by
    unfold f z S graphAt
    apply Continuous.div_const
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    simp_rw [width_eq _ _ _ ha hb]
    fun_prop
  let g (e : ℝ) := 480000*(z e+S e*f e)^2-(960000*S e+100*c^2)
  have h : 0 ≤ g 0 := by
    have cg : Continuous g := by unfold g z S; fun_prop
    apply ge_of_tendsto (cg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)] with e he hec
    change 0 < e at he
    change e < c at hec
    have md := le_max_left d e
    have ps : 1 ≤ S e := by unfold S; nlinarith
    have sq : (z e)^2 = t^2*S e := by unfold z; rw [mul_pow,Real.sq_sqrt (by linarith)]
    obtain ⟨r,h⟩ := mid_min_positive _ _ _ (max d e) (z e) hab hbc (max_le hcd hec.le)
      (he.trans_le (le_max_right _ _)) (mul_pos hp (Real.sqrt_pos.mpr (by linarith)))
      (by change _ ≤ 256*S e; rw [sq]; nlinarith [show 625*t^2 ≤ 256 by nlinarith])
      (by change 17*S e ≤ _; rw [sq]; nlinarith)
      (by unfold z; nlinarith [Real.one_le_sqrt.mpr ps])
    let u := 100*(a+b)+r*(c+max d e)
    change 48*(20000*S e+u^2-200*u*z e)+100*c^2 ≤ 200*u*S e*(48*f e) at h
    unfold g
    linarith only [h,sq_nonneg (u-100*(z e+S e*f e))]
  simp only [g,f,z,S,max_eq_left hd,hn,Real.sqrt_one,mul_one,one_mul] at h
  have nx : unitNormal ![a,b,c,d] := by simpa [unitNormal,Fin.sum_univ_four] using hn
  have p := volumeAt_nonneg ![a,b,c,d] t
  rw [volumeAt_graph _ _ nx,mag_of_sorted _ hab hbc hcd hd] at p
  change 0 ≤ graphAt a b c d t at p
  nlinarith [sq_pos_of_pos hc,Real.sqrt_nonneg 2]

theorem hausdorff_mid_min_extended (t : ℝ) (ht : Real.sqrt 2 - 1 < t) (hu : t ≤ 16/25) :
    let y : Vector4 := ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]
    let M := ENNReal.ofReal (Real.sqrt 2-t)
    unitNormal y ∧ μHE[3] (cubeSection y t) = M ∧
      ∀ x : Vector4, unitNormal x →
        M ≤ μHE[3] (cubeSection x t) ∧ (μHE[3] (cubeSection x t) = M ↔ orbit x y) := by
  intro y M
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 0 < t := by nlinarith [Real.sqrt_nonneg 2]
  have hb : (0:ℝ) ≤ Real.sqrt 2/2 := by positivity
  have n : (Real.sqrt 2/2)^2+(Real.sqrt 2/2)^2 = 1 := by nlinarith
  have ny : unitNormal y := by simpa [y,unitNormal,Fin.sum_univ_four] using n
  have lo : Real.sqrt 2-t < 1 := by linarith
  have ey : volumeAt y t = Real.sqrt 2-t := by
    have e := (PairSection.low le_rfl hb n hp.le (by linarith : t ≤ 1)).2.2.1.mpr
      (.inr ⟨rfl,lo.le⟩)
    rwa [min_eq_right lo.le] at e
  refine ⟨ny,by rw [hausdorff_section y _ ny,ey],?_⟩
  intro x hx
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have nonneg : 0 ≤ Real.sqrt 2-t := by nlinarith [Real.sqrt_nonneg 2]
  unfold M y
  rw [hausdorff_section x t hx,
    ENNReal.ofReal_eq_ofReal_iff (volumeAt_nonneg x t) nonneg,
    orbit_sorted_iff x (Real.sqrt 2/2) _ _ _ le_rfl hb le_rfl le_rfl,
    volumeAt_graph x t hx]
  rcases (hd.trans hcd).eq_or_lt with hc|hc
  · have ed : mag x 3 = 0 := by linarith
    have bp := hd.trans (hcd.trans hbc)
    rw [← hc,ed] at hn ⊢
    norm_num at hn
    have nx : unitNormal ![mag x 0,mag x 1,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using hn
    have p := PairSection.low hab bp hn hp.le (by linarith : t ≤ 1)
    dsimp only at p
    rw [min_eq_right lo.le,volumeAt_graph _ _ nx,
      mag_of_sorted ![mag x 0,mag x 1,0,0] hab bp le_rfl le_rfl] at p
    refine ⟨ENNReal.ofReal_le_ofReal p.1,?_⟩
    constructor
    · intro eq
      have ab := ((p.2.2.1.mp eq).resolve_left (fun h => lo.not_ge h.2)).1
      rw [← ab] at hn
      have a : mag x 0 = Real.sqrt 2/2 := by nlinarith
      exact ⟨a,ab.symm.trans a,rfl,rfl⟩
    · rintro ⟨a,b,_⟩
      exact p.2.2.1.mpr (.inr ⟨a.trans b.symm,lo.le⟩)
  · have strict := mid_strict _ _ _ _ _ hab hbc hcd hd hc hn ht hu
    exact ⟨ENNReal.ofReal_le_ofReal strict.le,iff_of_false strict.ne' (fun e => hc.ne' e.2.2.1)⟩


theorem hausdorff_mid_min (t : ℝ) (ht : Real.sqrt 2 - 1 < t) (hu : t ≤ 3/5) :
    let y : Vector4 := ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]
    let M := ENNReal.ofReal (Real.sqrt 2-t)
    unitNormal y ∧ μHE[3] (cubeSection y t) = M ∧
      ∀ x : Vector4, unitNormal x →
        M ≤ μHE[3] (cubeSection x t) ∧ (μHE[3] (cubeSection x t) = M ↔ orbit x y) :=
  hausdorff_mid_min_extended t ht (by linarith)

#print axioms hausdorff_mid_min_extended

#print axioms hausdorff_mid_min
end Cube4Maximum
