import DiagTailPartition
import DiagChord
import SlabFormula

namespace Cube4Maximum
open Subdivision
set_option maxHeartbeats 2000000

theorem diagTail_positive (t : ℝ) (hl : 54/100 ≤ t) (hu : t ≤ 82/100) :
    ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 < d → a^2+b^2+c^2+d^2=1 →
      (a-d)^2 ≤ 120000*(4/3*t-2/3*t^3+t^4/4-(∫ z in (0:ℝ)..t, graphAt a b c d z)) := by
  intro a b c d hab hbc hcd hd hn
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have ht : 0 < t := by linarith
  let x := row a b c d t
  have hs : barS x = 1 := by
    change a*a+b*b+c*c+d*d=1
    simpa only [sq] using hn
  have ne : x ≠ zero := fun h => ht.ne' (congrFun h 4)
  obtain ⟨r,hr,hL,hp⟩ := diagTailPartition x hab hbc hcd hd.le ht.le ne
    (by unfold diagTailH; rw [hs]; change 0 ≤ 10000*(t*t)-2916*1; nlinarith)
    (by unfold diagTailG; rw [hs]; change 0 ≤ 6724*1-10000*(t*t); nlinarith)
  let L := diagSlabL x r
  refine slab_chord_upper (L/100) a d t _ (div_nonneg hL (by norm_num)) (chord_range _ _ _ _ t hn r hr)
    hl hu ?_
  unfold diagTailP at hp
  rw [hs] at hp
  unfold x at hp
  rw [slab_total _ _ _ _ _ ha hb hc hd] at hp
  exact chord_cancel a b c d t L 7952 4361 _ ha hb hc hd hp

#print axioms diagTail_positive
end Cube4Maximum
