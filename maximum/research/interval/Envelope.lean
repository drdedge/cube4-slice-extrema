import Geometry
import Concentrate
import ParamRatio
import Tail
import Cross

namespace Cube4Maximum.IntervalA
open Set
set_option maxHeartbeats 1000000

theorem realise (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (h1 : u ≤ 1)
    (hl : 1-u < branchS t u) (hr : branchS t u < 1+u) :
    unitNormal (optimalNormal u) ∧ mag (optimalNormal u) = optimalNormal u ∧
      volumeAt (optimalNormal u) t = branchVolume t u := by
  let r := Real.sqrt (3+u^2)
  have hrp : 0 < r := by unfold r; positivity
  have hs : r^2 = 3+u^2 := Real.sq_sqrt (by positivity)
  let a := 1/r
  let d := u*a
  have hd : 0 < d := by unfold d a; positivity
  have hda : d ≤ a := by unfold d; exact mul_le_of_le_one_left (by unfold a; positivity) h1
  have n : a^2+a^2+a^2+d^2 = 1 := by
    unfold d a
    field_simp
    nlinarith
  have hn : unitNormal (optimalNormal u) := by
    unfold unitNormal
    rw [Fin.sum_univ_four]
    exact n
  have m : mag (optimalNormal u) = optimalNormal u :=
    mag_of_sorted _ le_rfl le_rfl hda hd.le
  refine ⟨hn,m,?_⟩
  rw [volumeAt_graph _ _ hn,m]
  change graphAt a a a d t = _
  change 1-u < t*r at hl
  change t*r < 1+u at hr
  have h := (ratio_param a d t hd hda n ht
    (by unfold d a; field_simp; linarith) (by unfold d a; field_simp; linarith)).1
  rwa [show d/a = u by unfold d a; field_simp] at h

def classification (t u : ℝ) : Prop :=
  unitNormal (optimalNormal u) ∧ unitNormal (optimalNormal 1) ∧
  volumeAt (optimalNormal u) t = branchVolume t u ∧
  volumeAt (optimalNormal 1) t = branchVolume t 1 ∧
  ∀ x : Vector4, unitNormal x →
    volumeAt x t ≤ max (branchVolume t u) (branchVolume t 1) ∧
    (volumeAt x t = max (branchVolume t u) (branchVolume t 1) ↔
      (branchVolume t 1 ≤ branchVolume t u ∧ orbit x (optimalNormal u)) ∨
      (branchVolume t u ≤ branchVolume t 1 ∧ orbit x (optimalNormal 1)))

theorem envelope (t : ℝ) (hl : 129/500 ≤ t) (hh : 13*t^2 < 1)
    (reduce : ∀ x ∈ orderedSphere, (∀ y ∈ orderedSphere, score t y ≤ score t x) →
      ∃ v : ℝ, 1/2 < v ∧ v ≤ 1 ∧ score t x = branchVolume t v ∧ pack x = optimalNormal v) :
    ∃ u ∈ U, Q u (branchS t u) = 0 ∧ classification t u ∧
      ∀ v ∈ U, branchVolume t v ≤ branchVolume t u := by
  have ht : 0 < t := by linarith
  have ht1 : t < 1 := by nlinarith
  obtain ⟨u,h1,h2,l,r,q,hfull⟩ := full_peak t hl hh
  have hu : u ∈ U := ⟨h1.le,h2.le⟩
  have best : ∀ v ∈ U, branchVolume t v ≤ branchVolume t u := by
    obtain ⟨w,w1,w2,_,_,qw,hw⟩ := branch_peak t hl hh
    have ew : w = u := (q_anti t hl hh).injOn ⟨w1.le,w2.le⟩ hu (qw.trans q.symm)
    subst w
    intro v hv
    by_cases e : v = u
    · rw [e]
    exact (hw v hv e).le
  have one : branchS t 1 = 2*t := by
    unfold branchS
    rw [show Real.sqrt (3+(1:ℝ)^2) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
    ring
  obtain ⟨nu,mu,vu⟩ := realise t u ht (by linarith) (by linarith) l r
  obtain ⟨nd,md,vd⟩ := realise t 1 ht (by norm_num) le_rfl (by linarith) (by linarith)
  let M := max (branchVolume t u) (branchVolume t 1)
  have sorted (x : Vector4) (n : unitNormal x) : pack.symm (mag x) ∈ orderedSphere := by
    obtain ⟨h,k,j,z⟩ := mag_sorted x
    exact ⟨h,k,j,z,mag_unit x n⟩
  have val (x : Vector4) (n : unitNormal x) : score t (pack.symm (mag x)) = volumeAt x t :=
    (volumeAt_graph _ _ n).symm
  have lower (z : Quad) (hm : ∀ y ∈ orderedSphere, score t y ≤ score t z) : M ≤ score t z :=
    max_le (vu.symm.le.trans ((val _ nu).symm.le.trans (hm _ (sorted _ nu))))
      (vd.symm.le.trans ((val _ nd).symm.le.trans (hm _ (sorted _ nd))))
  have casesMax (z : Quad) (hz : z ∈ orderedSphere)
      (hm : ∀ y ∈ orderedSphere, score t y ≤ score t z) :
      (score t z = branchVolume t u ∧ pack z = optimalNormal u) ∨
      (score t z = branchVolume t 1 ∧ pack z = optimalNormal 1) := by
    obtain ⟨v,hv,hv1,hzv,ez⟩ := reduce z hz hm
    by_cases e : v = u
    · subst v; exact Or.inl ⟨hzv,ez⟩
    by_cases f : v = 1
    · subst v; exact Or.inr ⟨hzv,ez⟩
    exact False.elim ((hfull v ⟨hv.le,hv1⟩ e f).not_ge ((lower z hm).trans hzv.le))
  have upper (y : Quad) (hy : y ∈ orderedSphere) : score t y ≤ M := by
    obtain ⟨z,hz,hm⟩ := score_attained t ht ht1
    apply (hm y hy).trans
    rcases casesMax z hz hm with ⟨e,_⟩|⟨e,_⟩
    · exact e.le.trans (le_max_left _ _)
    · exact e.le.trans (le_max_right _ _)
  refine ⟨u,hu,q,⟨nu,nd,vu,vd,?_⟩,best⟩
  intro x nx
  refine ⟨(val x nx).symm.le.trans (upper _ (sorted x nx)),?_⟩
  rw [orbit_iff,orbit_iff,mu,md]
  constructor
  · intro eq
    have h := (val x nx).trans eq
    have hm := fun y hy => (upper y hy).trans h.ge
    have H := casesMax _ (sorted x nx) hm
    rw [LinearEquiv.apply_symm_apply] at H
    rcases H with ⟨e,f⟩|⟨e,f⟩
    · exact Or.inl ⟨(le_max_right _ _).trans (h.ge.trans e.le),f⟩
    · exact Or.inr ⟨(le_max_left _ _).trans (h.ge.trans e.le),f⟩
  · rintro (⟨le,eq⟩|⟨le,eq⟩)
    · rw [max_eq_left le,← vu,← val _ nx,← val _ nu,eq,mu]
    · rw [max_eq_right le,← vd,← val _ nx,← val _ nd,eq,md]

end Cube4Maximum.IntervalA
