import RestPositive
import LateTriple
import PairSection

namespace Cube4Maximum.RestMin
noncomputable section
open Subdivision
set_option maxHeartbeats 2000000

def two : Vector4 := ![Real.sqrt 2/2,Real.sqrt 2/2,0,0]
def three : Vector4 := ![Real.sqrt 3/3,Real.sqrt 3/3,Real.sqrt 3/3,0]
def four : Vector4 := ![1/2,1/2,1/2,1/2]
def value (t : ℝ) := min (pair t) (min (triple t) (diag t))

private theorem candidates (t : ℝ) (ht : 16/25 ≤ t) (hu : t ≤ 1) :
    (unitNormal two ∧ volumeAt two t = pair t) ∧
    (unitNormal three ∧ volumeAt three t = triple t) ∧
    (unitNormal four ∧ volumeAt four t = diag t) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have nt : unitNormal two := by
    simp [two,unitNormal,Fin.sum_univ_four]
    linarith
  have nf : unitNormal four := by norm_num [four,unitNormal,Fin.sum_univ_four]
  refine ⟨⟨nt,?_⟩,?_,nf,?_⟩
  · have h : Real.sqrt 2-t ≤ 1 := by nlinarith
    have v := (PairSection.low (le_refl (Real.sqrt 2/2)) (by positivity) (by nlinarith)
      (by linarith : 0 ≤ t) hu).2.2.1.mpr (.inr ⟨rfl,h⟩)
    rw [min_eq_right h] at v
    exact v
  · obtain ⟨n,h⟩ := triple_cap t (by nlinarith) (by nlinarith [Real.sqrt_nonneg 3])
    refine ⟨n,h.trans ?_⟩
    unfold triple
    linear_combination (3*Real.sqrt 3/8-3*t/4)*s3
  · rw [volumeAt_graph four t nf,mag_of_sorted four (by norm_num [four])
      (by norm_num [four]) (by norm_num [four]) (by norm_num [four])]
    change graphAt (1/2) (1/2) (1/2) (1/2) t = _
    have h := graph_chamber (1/2) (1/2) (1/2) (1/2) t le_rfl le_rfl le_rfl
      (by norm_num) (by linarith) (by linarith) (by linarith)
    unfold chamber at h
    unfold diag
    linarith only [h]

def winners (x : Vector4) (t : ℝ) :=
  (pair t = value t ∧ orbit x two) ∨
  (triple t = value t ∧ orbit x three) ∨
  (diag t = value t ∧ orbit x four)

private theorem bound (x : Vector4) (hx : unitNormal x) (t : ℝ)
    (ht : 16/25 ≤ t) (hu : t ≤ 1) :
    value t ≤ volumeAt x t ∧ (volumeAt x t = value t → winners x t) := by
  obtain ⟨ab,bc,cd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp : value t ≤ pair t := min_le_left _ _
  have ht3 : value t ≤ triple t := (min_le_right _ _).trans (min_le_left _ _)
  have hd4 : value t ≤ diag t := (min_le_right _ _).trans (min_le_right _ _)
  have pair_win (e : pair t = value t) (h : mag x 0 = mag x 1) (c : mag x 2 = 0) :
      winners x t := by
    have d : mag x 3 = 0 := by linarith
    rw [h,c,d] at hn
    have b : mag x 1 = Real.sqrt 2/2 := by nlinarith [Real.sqrt_nonneg 2]
    exact .inl ⟨e,(orbit_sorted_iff x _ _ 0 0 le_rfl (by positivity) le_rfl le_rfl).mpr
      ⟨h.trans b,b,c,d⟩⟩
  rw [volumeAt_graph _ _ hx]
  rcases (hd.trans cd).eq_or_lt with hc|hc
  · have d : mag x 3 = 0 := by linarith
    have hb := hd.trans (cd.trans bc)
    rw [← hc,d] at hn ⊢
    norm_num at hn
    have ny : unitNormal ![mag x 0,mag x 1,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using hn
    have h := PairSection.low ab hb hn (by linarith : 0 ≤ t) hu
    dsimp only at h
    have p : Real.sqrt 2-t < 1 := by nlinarith
    rw [min_eq_right p.le,volumeAt_graph _ _ ny,
        mag_of_sorted ![mag x 0,mag x 1,0,0] ab hb le_rfl le_rfl] at h
    have l : pair t ≤ graphAt (mag x 0) (mag x 1) 0 0 t := h.1
    refine ⟨hp.trans l,fun eq => ?_⟩
    have v := le_antisymm (eq.le.trans hp) l
    exact pair_win (v.symm.trans eq) (((h.2.2.1.mp v).resolve_left
      (fun b => p.not_ge b.2)).1) hc.symm
  have h := closed t ht hu _ _ _ _ ab bc cd hd hc hn
  have l : value t ≤ lower (mag x 0) (mag x 1) (mag x 2) (mag x 3) t :=
    le_min (hp.trans (le_add_of_nonneg_right (by positivity)))
      (le_min (ht3.trans (le_add_of_nonneg_right (by positivity)))
        (hd4.trans (le_add_of_nonneg_right (by positivity))))
  refine ⟨l.trans h, fun eq => ?_⟩
  rw [eq,lower,min_le_iff,min_le_iff] at h
  rcases h with h|h|h
  · nlinarith only [h,hp,sq_nonneg (mag x 0-mag x 1),sq_pos_of_pos hc]
  · have a : mag x 0 = mag x 2 := by nlinarith [sq_nonneg (mag x 3)]
    have d : mag x 3 = 0 := by nlinarith [sq_nonneg (mag x 0-mag x 2)]
    have b : mag x 1 = mag x 2 := by linarith
    rw [a,b,d] at hn
    have v : mag x 2 = Real.sqrt 3/3 := by nlinarith [Real.sqrt_nonneg 3]
    refine .inr (.inl ⟨by nlinarith [sq_nonneg (mag x 0-mag x 2),sq_nonneg (mag x 3)],?_⟩)
    exact (orbit_sorted_iff x _ _ _ 0 le_rfl le_rfl (by positivity) le_rfl).mpr
      ⟨a.trans v,b.trans v,v,d⟩
  · have a : mag x 0 = mag x 3 := by nlinarith
    rw [a,show mag x 1 = mag x 3 by linarith,show mag x 2 = mag x 3 by linarith] at hn
    have v : mag x 3 = 1/2 := by nlinarith
    refine .inr (.inr ⟨by nlinarith [sq_nonneg (mag x 0-mag x 3)],?_⟩)
    exact (orbit_sorted_iff x _ _ _ _ le_rfl le_rfl le_rfl (by norm_num : (0:ℝ) ≤ 1/2)).mpr
      ⟨a.trans v,by linarith,by linarith,v⟩

theorem minimum (t : ℝ) (ht : 16/25 ≤ t) (hu : t ≤ 1) :
    (∃ y : Vector4, unitNormal y ∧ volumeAt y t = value t) ∧
    ∀ x : Vector4, unitNormal x →
      value t ≤ volumeAt x t ∧ (volumeAt x t = value t ↔ winners x t) := by
  obtain ⟨⟨n2,e2⟩,⟨n3,e3⟩,n4,e4⟩ := candidates t ht hu
  constructor
  · unfold value
    rcases le_total (pair t) (min (triple t) (diag t)) with h|h
    · exact ⟨two,n2,e2.trans (min_eq_left h).symm⟩
    rw [min_eq_right h]
    rcases le_total (triple t) (diag t) with g|g
    · exact ⟨three,n3,e3.trans (min_eq_left g).symm⟩
    · exact ⟨four,n4,e4.trans (min_eq_right g).symm⟩
  intro x hx
  obtain ⟨lo,eq⟩ := bound x hx t ht hu
  refine ⟨lo,eq,?_⟩
  have inv (y : Vector4) (hy : unitNormal y) (o : orbit x y) : volumeAt x t = volumeAt y t := by
    rw [volumeAt_graph _ _ hx,volumeAt_graph _ _ hy,(orbit_iff x y).mp o]
  rintro (⟨h,o⟩|⟨h,o⟩|⟨h,o⟩)
  · exact (inv two n2 o).trans (e2.trans h)
  · exact (inv three n3 o).trans (e3.trans h)
  · exact (inv four n4 o).trans (e4.trans h)

#print axioms minimum
end
end Cube4Maximum.RestMin
