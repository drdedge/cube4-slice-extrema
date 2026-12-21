import EnvEarlyPartition
import EnvMidPartition
import EnvLatePartition
import EnvelopeEstimates
import DiagSlabFinal

namespace Cube4Maximum
open SlabPeak Subdivision intervalIntegral
set_option maxHeartbeats 1600000

private theorem slab_in_pair (a b c d t : ℝ)
    (h : InCone ([(row 1 0 0 0 1),(row 1 1 0 0 0),(row 1 1 1 0 1),
      (row 2 2 1 1 2),(row 1 1 0 0 2)].map liftI) (row a b c d t)) :
    a-b+c+d ≤ t ∧ t ≤ a+b-c-d := by
  simp only [List.map_cons,List.map_nil,InCone] at h
  obtain ⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨s,hs,_,⟨u,hu,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩ := h
  have hA := congrFun ex 0
  have hB := congrFun ex 1
  have hC := congrFun ex 2
  have hD := congrFun ex 3
  have hT := congrFun ex 4
  norm_num [add,scale,zero,liftI,row] at hA hB hC hD hT
  constructor <;> linarith

private theorem slab_regular (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 < d) (n : a^2+b^2+c^2+d^2=1)
    (ht : (5/29 ≤ t ∧ t ≤ 23/100) ∨ (82/100 ≤ t ∧ t ≤ Real.sqrt (9/10))) :
    (∫ z in (0:ℝ)..t, graphAt a b c d z) ≤ cap t a c d := by
  have hc := hd.trans_le cd
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  have ne : row a b c d t ≠ zero := fun h => ha.ne' (congrFun h 0)
  have nn : barS (row a b c d t) = 1 := by simp only [sq] at n; exact n
  have finish (w : Nat) (hw : band w t)
      (p : envGoal w (row a b c d t) (slabNum (allSigns.map liftI) (row a b c d t))) :
      (∫ z in (0:ℝ)..t, graphAt a b c d z) ≤ cap t a c d := by
    rw [slab_total _ _ _ _ _ ha hb hc hd] at p
    exact estimate a b c d t _ ab bc cd hd n w hw p
  rcases ht with ⟨l,u⟩|⟨l,u⟩
  · apply finish 0 (.inl ⟨rfl,by linarith,u⟩)
    refine envEarlyPartition _ ab bc cd hd.le (by exact show 0 ≤ t by linarith) ne ?_ ?_
    · rw [envH,nn]
      change 0 ≤ 10000*(t*t)-289*1
      nlinarith
    · rw [envG,nn]
      change 0 ≤ 529*1-10000*(t*t)
      nlinarith
  have top : t ≤ 95/100 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 9/10 by norm_num)]
  have tp : 0 ≤ t := by linarith
  have p : (∃ w, band w t ∧ envGoal w (row a b c d t)
      (slabNum (allSigns.map liftI) (row a b c d t))) ∨ (a-b+c+d ≤ t ∧ t ≤ a+b-c-d) := by
    by_cases h : 1000000*(t*t) ≤ 687091
    · have q := envMidPartition (row a b c d t) ab bc cd hd.le tp ne
        (by rw [envH,nn]; change 0 ≤ 10000*(t*t)-6724*1; nlinarith)
        (by rw [envG,nn]; change 0 ≤ 687091*1-1000000*(t*t); linarith)
      exact q.imp (fun f => ⟨1,.inr (.inl ⟨rfl,l,by nlinarith⟩),f⟩) (slab_in_pair _ _ _ _ _)
    · have q := envLatePartition (row a b c d t) ab bc cd hd.le tp ne
        (by rw [envH,nn]; change 0 ≤ 1000000*(t*t)-687091*1; linarith)
        (by rw [envG,nn]; change 0 ≤ 9025*1-10000*(t*t); nlinarith)
      exact q.imp (fun f => ⟨2,.inr (.inr ⟨rfl,l,top⟩),f⟩) (slab_in_pair _ _ _ _ _)
  rcases p with ⟨w,hw,p⟩|⟨lo,hi⟩
  · exact finish w hw p
  have hx : unitNormal ![a,b,c,d] := by simpa [unitNormal,Fin.sum_univ_four] using n
  have e : slabAt ![a,b,c,d] t = ∫ z in (0:ℝ)..t, graphAt a b c d z := by
    apply integral_congr
    intro z _
    rw [volumeAt_graph _ _ hx,mag_of_sorted _ ab bc cd hd.le]
    rfl
  rw [← e]
  exact pair_chamber a b c d t ab bc cd hd n l top lo hi

theorem slab_envelope (a b c d t : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (hd : 0 ≤ d) (hc : 0 < c) (n : a^2+b^2+c^2+d^2=1)
    (ht : (5/29 ≤ t ∧ t ≤ 23/100) ∨ (82/100 ≤ t ∧ t ≤ Real.sqrt (9/10))) :
    slabAt ![a,b,c,d] t < Pair.tail t (Pair.peak t) ∨
    (slabAt ![a,b,c,d] t ≤ 4*t/3-2*t^3/3+t^4/4 ∧
      (slabAt ![a,b,c,d] t = 4*t/3-2*t^3/3+t^4/4 → a=d)) := by
  have hx : unitNormal ![a,b,c,d] := by simpa [unitNormal,Fin.sum_univ_four] using n
  have e : slabAt ![a,b,c,d] t = ∫ z in (0:ℝ)..t, graphAt a b c d z := by
    apply integral_congr
    intro z _
    rw [volumeAt_graph _ _ hx,mag_of_sorted _ ab bc cd hd]
    rfl
  rw [e]
  rcases eq_or_ne a d with h|h
  · have b' : b = a := by linarith
    have c' : c = a := by linarith
    rw [b',c',← h] at n ⊢
    have a' : a = 1/2 := by nlinarith
    have h₁ : 0 ≤ t := by rcases ht with ⟨l,_⟩|⟨l,_⟩ <;> linarith
    have h₂ : t ≤ 1 := by
      rcases ht with ⟨_,u⟩|⟨_,u⟩
      · linarith
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 9/10 by norm_num)]
    rw [a',slab_diagonal_value t h₁ h₂]
    exact .inr ⟨le_rfl,fun _ => rfl⟩
  have bound := slab_limit_upper t (cap t) (by unfold cap; fun_prop)
    (fun A B C D l m u p q => slab_regular A B C D t l m u p q ht) a b c d ab bc cd hd hc n
  have loss : 0 < min (c^2) ((a-d)^2)/1000000 :=
    div_pos (lt_min (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) (by norm_num)
  unfold cap at bound
  rcases lt_max_iff.mp (lt_of_le_of_lt bound (sub_lt_self _ loss)) with f|f
  · exact .inl f
  · exact .inr ⟨f.le,fun g => (f.ne g).elim⟩

#print axioms slab_envelope
end Cube4Maximum
