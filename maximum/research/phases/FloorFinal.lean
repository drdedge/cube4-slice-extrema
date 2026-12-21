import FloorMin
import FloorLimit
import FloorPartition

namespace Cube4Maximum
open MeasureTheory Floor Subdivision
set_option maxHeartbeats 1800000

private theorem floor_positive (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1) (ht : 11/10 ≤ t) (hu : t ≤ 5/3)
    (h : t < a+b+c+d) :
    (a-d)^2 ≤ 100000*((2-t)^4-12*(1-slab a b c d t)) := by
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have ne : row a b c d t ≠ zero := fun h => ha.ne' (congrFun h 0)
  have nn : barS (row a b c d t) = 1 := by
    simp only [sq] at n
    exact n
  have hh : 0 ≤ floorH (row a b c d t) := by
    rw [floorH,nn]
    change 0 ≤ 10000*(t*t)-12100*1
    nlinarith
  have hg : 0 ≤ floorG (row a b c d t) := by
    rw [floorG,nn]
    change 0 ≤ 25*1-9*(t*t)
    nlinarith
  have tp : 0 < t := by linarith
  rcases floorPartition (row a b c d t) ab bc cd hd.le tp.le ne hh hg ha with
      ⟨l,hl,hq,p⟩|ex
  · rw [nn] at hq
    have bound := floor_bound l t hl.le (by nlinarith) ht
    rw [slab_total _ _ _ _ _ ha hb hc hd, floorP,nn] at p
    change 0 ≤ 16*(a*b*c*d)*(100000*floorB l 1 t-1000*1000^4*l*1*(a-d)^2)-
      100000000*1000^4*l*1^2*(192*a*b*c*d*(1-slab a b c d t)) at p
    apply le_of_mul_le_mul_left _ (by positivity : 0 < l*(a*b*c*d))
    linarith only [p,mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ a*b*c*d)]
  · unfold floorEmpty at ex
    simp only [List.map_cons,List.map_nil,InCone] at ex
    obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs,_,⟨u,hu',_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,e⟩ := ex
    have hA := congrFun e 0
    have hB := congrFun e 1
    have hC := congrFun e 2
    have hD := congrFun e 3
    have hT := congrFun e 4
    norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
    linarith

private theorem floor_mid_support (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 ≤ d) (n : a^2+b^2+c^2+d^2=1) (ht : 11/10 ≤ t) (hu : t ≤ 5/3) (h : t < a+b+c+d) :
    1-(2-t)^4/12 ≤ slab a b c d t ∧
      (slab a b c d t = 1-(2-t)^4/12 ↔ a=1/2 ∧ b=1/2 ∧ c=1/2 ∧ d=1/2) := by
  have gap := floor_limit a b c d t ab bc cd hd n ht h
    (fun A B C D l m u p q => floor_positive A B C D t l m u p q ht hu)
  refine ⟨by linarith [sq_nonneg (a-d)],?_⟩
  constructor
  · intro e
    have eq : a = d := by nlinarith
    have b' : b = a := by linarith
    have c' : c = a := by linarith
    rw [b',c',← eq] at n
    have : a = 1/2 := by nlinarith
    exact ⟨this,b'.trans this,c'.trans this,eq.symm.trans this⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    have E := cap_formula _ _ _ _ t ab bc cd (by norm_num) (by linarith) h (by linarith)
    unfold cap at E
    norm_num at E
    linarith only [E]

theorem mid_floor_min (x : Vector4) (t : ℝ) (hx : unitNormal x)
    (ht : 11/10 ≤ t) (hu : t ≤ 5/3) :
    ENNReal.ofReal (1-(2-t)^4/12) ≤ volume (slabSet x t) ∧
      (volume (slabSet x t) = ENNReal.ofReal (1-(2-t)^4/12) ↔
        orbit x ![1/2,1/2,1/2,1/2]) := by
  have low : 0 ≤ 1-(2-t)^4/12 := by
    have h : (2-t)^4 ≤ 1^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  obtain ⟨ab,bc,cd,hd⟩ := mag_sorted x
  rw [orbit_sorted_iff x (1/2) (1/2) (1/2) (1/2) le_rfl le_rfl le_rfl (by norm_num)]
  rcases le_or_gt (mag x 0 + mag x 1 + mag x 2 + mag x 3) t with h|h
  · have s : ∑ i, |x i| ≤ t := by
      rw [← Equiv.sum_comp (orderAbs x) (fun i => |x i|), Fin.sum_univ_four]
      exact h
    rw [(slab_full _ _).mpr s]
    have l : ENNReal.ofReal (1-(2-t)^4/12) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (sub_lt_self _ (div_pos (pow_pos (by linarith) _) (by norm_num)))
    refine ⟨l.le,iff_of_false l.ne' ?_⟩
    rintro ⟨a,b,c,d⟩
    linarith
  rw [volume_slab4 x t hx (by linarith)]
  apply ofReal_min_iff low
  have e : slabAt x t = slab (mag x 0) (mag x 1) (mag x 2) (mag x 3) t :=
    intervalIntegral.integral_congr (fun z _ => volumeAt_graph x z hx)
  rw [e]
  exact floor_mid_support _ _ _ _ _ ab bc cd hd (mag_unit x hx) ht hu h

theorem mid_floor_attained (t : ℝ) (ht : 11/10 ≤ t) (hu : t ≤ 5/3) :
    ∃ x : Vector4, unitNormal x ∧ volume (slabSet x t) = ENNReal.ofReal (1-(2-t)^4/12) := by
  let x : Vector4 := ![1/2,1/2,1/2,1/2]
  have hx : unitNormal x := by norm_num [unitNormal, x, Fin.sum_univ_succ]
  exact ⟨x,hx,(mid_floor_min x t hx ht hu).2.mpr ((orbit_iff _ _).mpr rfl)⟩

#print axioms mid_floor_min
#print axioms mid_floor_attained
end Cube4Maximum
