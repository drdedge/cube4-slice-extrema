import Peak
import Start
import Walls

namespace Cube4Maximum.Subdivision
set_option maxHeartbeats 1800000

private theorem coord0 {R : Type} (a b c d t : R) : row a b c d t 0 = a := rfl
private theorem coord1 {R : Type} (a b c d t : R) : row a b c d t 1 = b := rfl
private theorem coord2 {R : Type} (a b c d t : R) : row a b c d t 2 = c := rfl
private theorem coord3 {R : Type} (a b c d t : R) : row a b c d t 3 = d := rfl
private theorem coord4 {R : Type} (a b c d t : R) : row a b c d t 4 = t := rfl

private theorem empty_le (x : Point ℝ) (hx : InCone (emptyRays.map liftI) x) :
    x 0 ≤ x 4 := by
  simp only [emptyRays,List.map_cons,List.map_nil,InCone] at hx
  rcases hx with ⟨a,ha,_,⟨b,hb,_,⟨c,hc,_,⟨d,hd,_,⟨e,he,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  simp only [add,scale,zero,liftI,coord0,coord4]
  norm_num
  linarith

private theorem formula8 (x : Point ℝ) :
    num ((allSigns.take 8).map liftI) x x x x =
      48*x 4*x 1*x 2*x 3 := by
  simp only [allSigns,List.take,List.map_cons,List.map_nil,num,term,wall,liftI,
    coord0,coord1,coord2,coord3]
  norm_num
  ring

private theorem formula4 (x : Point ℝ) :
    num ((allSigns.take 4).map liftI) x x x x =
      24*x 4*(x 0+x 1-x 4)*x 2*x 3 := by
  simp only [allSigns,List.take,List.map_cons,List.map_nil,num,term,wall,liftI,
    coord0,coord1,coord2,coord3]
  norm_num
  ring

theorem resolve_traps (x : Point ℝ) (hab : x 1 ≤ x 0) (hbc : x 2 ≤ x 1)
    (hcd : x 3 ≤ x 2) (hd : 0 ≤ x 3)
    (hn : x 0^2+x 1^2+x 2^2+x 3^2 = 1) (ht : x 4 = Real.sqrt 2-1)
    (h : total (allSigns.map liftI) x = num ((allSigns.take 8).map liftI) x x x x ∨
      total (allSigns.map liftI) x = num ((allSigns.take 4).map liftI) x x x x ∨
      48*41421357*x 0*x 1*x 2*x 3 ≤ 100000000*total (allSigns.map liftI) x ∨
      InCone (emptyRays.map liftI) x) :
    48*x 4*x 0*x 1*x 2*x 3 ≤ total (allSigns.map liftI) x := by
  have hc := hd.trans hcd
  have hb := hc.trans hbc
  have ha := hb.trans hab
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have hpos : 0 ≤ x 4 := by nlinarith
  have hu : x 4 ≤ 41421357/100000000 := by nlinarith
  rcases h with h | h | h | h
  · rw [h,formula8]
    have h1 : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ x 4*x 1*x 2*x 3 by positivity)]
  · rw [h,formula4]
    have h1 : 1 ≤ x 0 + x 1 := by
      have h2 := mul_le_mul hbc (hbc.trans hab) hc hb
      have h3 := mul_le_mul (hcd.trans hbc) (hcd.trans (hbc.trans hab)) hd hb
      nlinarith
    have h2 : x 0 + x 1 ≤ Real.sqrt 2 := by
      nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
    have h3 : 2*x 0*x 1 ≤ x 0+x 1-x 4 := by
      nlinarith [sq_nonneg (x 0-x 1),mul_nonneg (sub_nonneg.mpr h2)
        (show 0 ≤ Real.sqrt 2+x 0+x 1-2 by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h3)
      (show 0 ≤ x 4*x 2*x 3 by positivity)]
  · nlinarith only [h,mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ x 0*x 1*x 2*x 3 by positivity)]
  · have h0 : x 0 ≤ 42/100 := by linarith [empty_le x h]
    have sm (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ x 0) : y^2 ≤ (42/100:ℝ)^2 :=
      pow_le_pow_left₀ hy (hy'.trans h0) 2
    linarith [sm _ ha le_rfl,sm _ hb hab,sm _ hc (hbc.trans hab),
      sm _ hd (hcd.trans (hbc.trans hab))]

#print axioms resolve_traps
end Cube4Maximum.Subdivision
