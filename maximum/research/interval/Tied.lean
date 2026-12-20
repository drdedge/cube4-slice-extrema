import SymParam
import Formula
import Concentrate
import LocalSort

namespace Cube4Maximum
set_option maxHeartbeats 600000

theorem tie_of_chamber (a b c d t : ℝ) (ht : 0 < t) (ht' : t < 1 / Real.sqrt 13)
    (hx : (a,b,c,d) ∈ orderedSphere)
    (hmax : ∀ y ∈ orderedSphere, score t y ≤ graphAt a b c d t)
    (hd : 0 < d) (hl : a+b-c-d < t) (hu : t < -a+b+c+d)
    (hf : Real.sqrt 13 < 3*graphAt a b c d t) : a = b ∧ b = c := by
  change b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d ∧ a^2+b^2+c^2+d^2 = 1 at hx
  obtain ⟨hab,hbc,hcd,_,hn⟩ := hx
  apply symmetry_param a b c d t (graphAt a b c d t) hab hbc hcd hd.le hl.le ht' hf hn
    (graph_chamber a b c d t hab hbc hcd hd ht hl.le hu.le)
  apply sorted_cap a b c d t _ hab hbc hcd hd hl hu
  intro A B C D AB BC CD D0 n lo up
  have pd : 0 < D := by
    by_contra! h
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
    have q : 2 < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
    have ht2 : t < 1/2 := ht'.trans (one_div_lt_one_div_of_lt (by norm_num) q)
    have e : A = t := by linarith
    have f : B = t := by linarith
    have g : C = t := by linarith
    rw [e,f,g,show D = 0 by linarith] at n
    nlinarith
  rw [graph_chamber A B C D t AB BC CD pd ht lo up]
  have pc := pd.trans_le CD
  have pb := pc.trans_le BC
  have pa := pb.trans_le AB
  exact mul_le_mul_of_nonneg_left (hmax (A,B,C,D) ⟨AB,BC,CD,D0,n⟩) (by positivity)

theorem tied_near (t : ℝ) (ht : 0 < t) (ht' : t < 1 / Real.sqrt 13)
    (x : Quad) (hx : x ∈ orderedSphere)
    (hmax : ∀ y ∈ orderedSphere, score t y ≤ score t x)
    (hint : interiorRegion t x) : x.1 = x.2.1 ∧ x.2.1 = x.2.2.1 := by
  obtain ⟨hd,hl,hu,_,_,hf⟩ := hint
  exact tie_of_chamber x.1 x.2.1 x.2.2.1 x.2.2.2 t ht ht' hx hmax hd hl hu hf

#print axioms tied_near
end Cube4Maximum
