import HighLink
import Pair
import SlabVolume

namespace Cube4Maximum
open MeasureTheory

private theorem peak_right {t : ℝ} (ht : 0 < t) (hl : 9/10 ≤ t^2) (hu : t < 1) :
    Pair.peak t = 1/t ∧ Pair.tail t (Pair.peak t) = (1+t^2)/2 := by
  have hs : 1 < Real.sqrt 2 * t := by
    have sq : (Real.sqrt 2*t)^2 = 2*t^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith [show 0 < Real.sqrt 2*t by positivity]
  rw [Pair.peak_value ht hu, ite_eq_right hs.not_ge]
  exact ⟨min_eq_right ((div_le_iff₀ ht).mpr hs.le), rfl⟩

private theorem high_sorted (a b c d t : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 0 ≤ d) (hn : a^2+b^2+c^2+d^2=1) (ht : 0 < t) (hl : 9/10 ≤ t^2) (hu : t < 1) :
    slabAt ![a,b,c,d] t ≤ (1+t^2)/2 ∧
    (slabAt ![a,b,c,d] t = (1+t^2)/2 ↔ c = 0 ∧ d = 0 ∧ a+b = 1/t) := by
  rcases (hd.trans hcd).eq_or_lt with hc|hc
  · have hb := hd.trans (hcd.trans hbc)
    have ed : d = 0 := by linarith
    subst d
    subst c
    norm_num at hn
    obtain ⟨_,le,_,eq⟩ := Pair.envelope a b t hab hb hn ht hu
    obtain ⟨e,v⟩ := peak_right ht hl hu
    rw [v,e] at eq
    exact ⟨le.trans_eq v,by simpa using eq⟩
  by_cases h : a-b+c+d ≤ t ∧ t ≤ a+b-c-d
  · obtain ⟨le,eq⟩ := slab_pair_bound a b c d t hab hbc hcd hd hn (hc.trans_le hbc)
      h.1 h.2 (by linarith)
    exact ⟨le,by simp [eq,hc.ne']⟩
  have out : a-b+c+d > t ∨ a+b-c-d < t := by
    by_contra! hh
    exact h hh
  have strict := high_strict a b c d t hab hbc hcd hd hc hn ht hl (by nlinarith) out
  exact ⟨strict.le,iff_of_false strict.ne (fun p => hc.ne' p.1)⟩

/-- The moving pair is unique up to signed permutations. -/
theorem high_slab_max {t : ℝ} (ht : 0 < t) (hl : 9/10 ≤ t^2) (hu : t < 1) :
    ∃ a b : ℝ, b ≤ a ∧ 0 ≤ b ∧ a+b = 1/t ∧ unitNormal ![a,b,0,0] ∧
      volume (slabSet ![a,b,0,0] t) = ENNReal.ofReal ((1+t^2)/2) ∧
      ∀ x : Vector4, unitNormal x →
        volume (slabSet x t) ≤ ENNReal.ofReal ((1+t^2)/2) ∧
        (volume (slabSet x t) = ENNReal.ofReal ((1+t^2)/2) ↔ orbit x ![a,b,0,0]) := by
  obtain ⟨a,b,ab,hb,n,v⟩ := Pair.maximum_attained ht hu
  obtain ⟨e,val⟩ := peak_right ht hl hu
  have sum := ((Pair.envelope a b t ab hb n ht hu).2.2.2.mp v).trans e
  have ny : unitNormal ![a,b,0,0] := by simpa [unitNormal,Fin.sum_univ_four] using n
  refine ⟨a,b,ab,hb,sum,ny,by rw [volume_slab4 _ _ ny ht.le,v,val],?_⟩
  intro x hx
  obtain ⟨hab,hbc,hcd,hd⟩ := mag_sorted x
  have hn := mag_unit x hx
  let y : Vector4 := ![mag x 0,mag x 1,mag x 2,mag x 3]
  have hy : unitNormal y := by simpa [unitNormal,y,Fin.sum_univ_four] using hn
  have es : slabAt x t = slabAt y t := by
    apply intervalIntegral.integral_congr
    intro z _
    rw [volumeAt_graph _ _ hx,volumeAt_graph _ _ hy,mag_of_sorted y hab hbc hcd hd]
    rfl
  obtain ⟨bound,eq⟩ := high_sorted _ _ _ _ _ hab hbc hcd hd hn ht hl hu
  have nn : 0 ≤ slabAt x t := intervalIntegral.integral_nonneg ht.le fun s _ => volumeAt_nonneg x s
  rw [volume_slab4 x t hx ht.le,ENNReal.ofReal_eq_ofReal_iff nn (by positivity),es,
      orbit_sorted_iff x a b 0 0 ab hb le_rfl le_rfl]
  refine ⟨ENNReal.ofReal_le_ofReal bound,eq.trans ?_⟩
  constructor
  · rintro ⟨c,d,s⟩
    rw [c,d] at hn
    norm_num at hn
    obtain ⟨l,r⟩ := Pair.sum_injective hab ab hn n (s.trans sum.symm)
    exact ⟨l,r,c,d⟩
  · rintro ⟨l,r,c,d⟩
    exact ⟨c,d,by rw [l,r,sum]⟩

#print axioms high_slab_max
end Cube4Maximum
