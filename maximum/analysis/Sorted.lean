import Exclusion
import Compact
import Ratio
import LocalSort
namespace Cube4Maximum
noncomputable section

theorem tied_max {a b c d : ℝ} (h : Closed14 a b c d)
    (hi : 120778/100000 < ratio a b c d)
    (hm : ∀ A B C D : ℝ, Closed14 A B C D → ratio A B C D ≤ ratio a b c d) :
    a = b ∧ b = c := by
  have hd := h.pos
  obtain ⟨hab,hbc,hcd,_,hn,hl,hu⟩ := h
  have hh : 120778/100000 < signedValue a b c d := by
    rw [signed_closed a b c d hab hbc hcd hd.le hl hu]
    exact hi
  obtain ⟨l,r⟩ := exclusion a b c d hab hbc hcd hd hn hh
  have hc := hd.trans_le hcd
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  apply symmetry a b c d (27/100) (ratio a b c d) hab hbc hcd hd.le
    (by linarith) (by linarith) hn
  · unfold ratio
    field_simp
  apply sorted_cap a b c d _ _ hab hbc hcd hd l r
  intro A B C D AB BC CD D0 norm lo up
  have H : Closed14 A B C D := ⟨AB,BC,CD,D0,norm,lo,up⟩
  have pd := H.pos
  have pc := pd.trans_le CD
  have pb := pc.trans_le BC
  have pa := pb.trans_le AB
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < 48*A*B*C*D)).mp (hm A B C D H)

theorem sorted_maximum :
    ∃ u : ℝ, 53567753/100000000 < u ∧ u < 53567754/100000000 ∧ poly u = 0 ∧
      (∃ a d : ℝ, 0 < d ∧ d < a ∧ a^2+a^2+a^2+d^2 = 1 ∧
        signedValue a a a d = branchVolume u) ∧
      ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 < d →
        a^2+b^2+c^2+d^2 = 1 → signedValue a b c d ≤ branchVolume u ∧
        (signedValue a b c d = branchVolume u →
          a = b ∧ b = c ∧ a = 1 / Real.sqrt (3+u^2) ∧ d = u*a) := by
  obtain ⟨u,h1,h2,hp,hi,unique⟩ := branch_peak
  obtain ⟨x,y,hy,hyx,n,l,r,e⟩ := peak_normal u h1 h2
  have hx := hy.trans hyx
  have hxv : ratio x x x y = branchVolume u := by
    unfold ratio
    rw [e]
    field_simp
  refine ⟨u,h1,h2,hp,⟨x,y,hy,hyx,n,?_⟩,?_⟩
  · rw [signed_closed x x x y le_rfl le_rfl hyx.le hy.le l.le r.le]
    exact hxv
  obtain ⟨A,B,C,D,H,hm⟩ := chamber_max
  have lower := hm x x x y ⟨le_rfl,le_rfl,hyx.le,hy.le,n,l.le,r.le⟩
  rw [hxv] at lower
  have upper : ratio A B C D ≤ branchVolume u := by
    obtain ⟨rfl,rfl⟩ := tied_max H (hi.trans_le lower) hm
    have hd := H.pos
    have hda := H.2.2.1
    have ha := hd.trans_le hda
    unfold ratio
    rw [(symmetric_ratio _ _ hd hda H.2.2.2.2.1).1]
    by_cases he : D/A = u
    · exact le_of_eq (congrArg branchVolume he)
    exact (unique _ (div_pos hd ha) ((div_le_one ha).mpr hda) he).le
  intro a b c d hab hbc hcd hd hn
  by_cases low : signedValue a b c d < branchVolume u
  · exact ⟨low.le,fun he => False.elim (low.ne he)⟩
  obtain ⟨hl,hu⟩ := exclusion a b c d hab hbc hcd hd hn (hi.trans_le (le_of_not_gt low))
  have h : Closed14 a b c d := ⟨hab,hbc,hcd,hd.le,hn,hl.le,hu.le⟩
  rw [signed_closed a b c d hab hbc hcd hd.le hl.le hu.le]
  refine ⟨(hm a b c d h).trans upper,?_⟩
  intro eq
  change ratio a b c d = branchVolume u at eq
  obtain ⟨rfl,rfl⟩ := tied_max h (eq.symm ▸ hi : 120778/100000 < ratio a b c d)
    (fun w x y z k => (hm w x y z k).trans (upper.trans eq.ge))
  obtain ⟨ev,ea⟩ := symmetric_ratio a d hd hcd hn
  have ha := hd.trans_le hcd
  have eu : d/a = u := by
    by_contra ne
    exact (unique _ (div_pos hd ha) ((div_le_one ha).mpr hcd) ne).ne (ev.symm.trans eq)
  rw [eu] at ea
  exact ⟨rfl,rfl,ea,(div_eq_iff ha.ne').mp eu⟩

#print axioms sorted_maximum
end
end Cube4Maximum
