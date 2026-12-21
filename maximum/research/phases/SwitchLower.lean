import SwitchLimit
import SwitchPairPartition
import SwitchMixedPartition
import SlabNear
import Phase4
import SlabVolume

namespace Cube4Maximum.Switch
open Floor Subdivision MeasureTheory
set_option maxHeartbeats 2500000

private theorem outside (a b c d t : ℝ) (h : t < a+b+c+d) (lo : a-b-c-d < t)
    (hx : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 2),(row 1 1 1 0 3),(row 1 1 1 1 4),
      (row 0 0 0 0 1)].map liftI) (row a b c d t) ∨
      InCone ([(row 1 0 0 0 0),(row 1 1 0 0 0),(row 2 1 1 0 0),(row 3 1 1 1 0),
      (row 1 0 0 0 1)].map liftI) (row a b c d t)) : False := by
  rcases hx with ex|ex
  all_goals
    simp only [List.map_cons,List.map_nil,InCone] at ex
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs,_,⟨u,hu',_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,e⟩ := ex
    have hA := congrFun e 0
    have hB := congrFun e 1
    have hC := congrFun e 2
    have hD := congrFun e 3
    have hT := congrFun e 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
    linarith only [h,lo,hA,hB,hC,hD,hT,hp,hq,hr,hs,hu']

private theorem positive (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1) (ht : 2*(Real.sqrt 2-1) < t)
    (hu : t ≤ 11/10) (h : t < a+b+c+d) (lo : a-b-c-d < t) :
    score a c d t ≤ slab a b c d t := by
  have ha := ((hd.trans_le cd).trans_le bc).trans_le ab
  have ne : row a b c d t ≠ zero := fun h => ha.ne' (congrFun h 0)
  have nn : barS (row a b c d t) = 1 := by
    simp only [sq] at n
    exact n
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have lb : 828427/1000000 < t := by nlinarith [Real.sqrt_nonneg 2]
  have tp : 0 < t := by linarith
  rcases le_total (101/100) t with he|he
  · have hh : 0 ≤ switchH true (row a b c d t) := by
      rw [switchH,nn]
      change 0 ≤ 10000*(t*t)-10201*1
      nlinarith
    have hg : 0 ≤ switchG true (row a b c d t) := by
      rw [switchG,nn]
      change 0 ≤ 121*1-100*(t*t)
      nlinarith
    rcases switchMixedPartition _ ab bc cd hd.le tp.le ne hh hg with p|ex
    · exact corrected _ _ _ _ _ ab bc cd hd n tp true (fun _ => he) p
    · exact (outside a b c d t h lo ex).elim
  · have hh : 0 ≤ switchH false (row a b c d t) := by
      rw [switchH,nn]
      change 0 ≤ 100000*(t*t)-68629*1
      nlinarith
    have hg : 0 ≤ switchG false (row a b c d t) := by
      rw [switchG,nn]
      change 0 ≤ 10201*1-10000*(t*t)
      nlinarith
    rcases switchPairPartition _ ab bc cd hd.le tp.le ne hh hg with p|ex
    · exact corrected _ _ _ _ _ ab bc cd hd n tp false (by simp) p
    · exact (outside a b c d t h lo ex).elim

theorem lower (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (n : a^2+b^2+c^2+d^2=1)
    (ht : 2*(Real.sqrt 2-1) < t) (hu : t ≤ 11/10) :
    pair t < slab a b c d t ∨ (101/100 ≤ t ∧
      ((triple t ≤ slab a b c d t ∧ (slab a b c d t = triple t → a=c ∧ d=0)) ∨
       (diag t ≤ slab a b c d t ∧ (slab a b c d t = diag t → a=d)))) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have low : 11/10 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have tp : 0 < t := by linarith
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have hx : unitNormal ![a,b,c,d] := by simpa [unitNormal,Fin.sum_univ_four] using n
  have e : slabAt ![a,b,c,d] t = slab a b c d t := by
    apply intervalIntegral.integral_congr
    intro z _
    rw [volumeAt_graph _ _ hx,mag_of_sorted _ ab bc cd hd]
    rfl
  rcases lt_or_ge t (a+b+c+d) with h|h
  · rcases lt_or_ge (a-b-c-d) t with lo|lo
    · have q := closed a b c d t ab bc cd hd n hc h lo
        (fun A B C D l m u p r => positive A B C D t l m u p r ht hu)
      have hp : pair t < pair t+c^2/200000 := by
        exact lt_add_of_pos_right _ (by positivity)
      unfold score at q
      split at q
      · rename_i z
        rcases min_le_iff.mp q with f|f
        · exact .inl (hp.trans_le f)
        refine .inr ⟨z,?_⟩
        rcases min_le_iff.mp f with g|g
        · left
          refine ⟨by nlinarith [sq_nonneg (a-c),sq_nonneg d],fun eq => ?_⟩
          constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg d]
        · right
          exact ⟨by nlinarith [sq_nonneg (a-d)],fun eq => by nlinarith⟩
      · exact .inl (hp.trans_le q)
    · left
      rw [← e,slab_plateau a b c d t ab bc cd hd n tp.le lo]
      have az : a ≤ 1 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
      apply lt_of_lt_of_le _ ((le_div_iff₀ ha).mpr (mul_le_of_le_one_right tp.le az))
      unfold pair
      nlinarith [mul_pos tp (sub_pos.mpr ht)]
  · left
    have sum : ∑ i, |(![a,b,c,d] : Vector4) i| ≤ t := by
      simpa [Fin.sum_univ_four,abs_of_nonneg ha.le,abs_of_nonneg hb.le,
        abs_of_nonneg hc.le,abs_of_nonneg hd] using h
    have full := (slab_full _ _).mpr sum
    rw [volume_slab4 _ _ hx tp.le,e] at full
    have lt : pair t < 1 := by
      unfold pair
      nlinarith [sq_pos_of_pos (show 0 < Real.sqrt 2-t by linarith)]
    apply lt_of_not_ge
    intro g
    have w := ENNReal.ofReal_le_ofReal g
    rw [full] at w
    exact (show ENNReal.ofReal (pair t) < 1 by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr lt).not_ge w

#print axioms lower
end Cube4Maximum.Switch
