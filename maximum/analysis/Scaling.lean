import Volume
namespace Cube4Maximum
open Subdivision
noncomputable section

-- Homogeneous form for a non-unit positive normal. The offset in doubled
-- coordinates scales with its length r.
def positiveSum (ss : List (Point ℝ)) (v : Point ℝ) :=
  (ss.map fun s => s 0*s 1*s 2*s 3 * (max (wall s v) 0)^3).sum

private theorem scaled_total (ss : List (Point ℝ)) (a b c d r : ℝ) (hr : 0 < r) :
    total ss (row (a/r) (b/r) (c/r) (d/r) (27/100)) =
      (27/100)/r^3 * positiveSum ss (row a b c d (27/100*r)) := by
  induction ss with
  | nil => simp [positiveSum,total]
  | cons s ss ih =>
    let v := row a b c d (27/100*r)
    let u := row (a/r) (b/r) (c/r) (d/r) (27/100)
    have hw : wall s u = wall s v / r := by
      change s 0*(a/r)+s 1*(b/r)+s 2*(c/r)+s 3*(d/r)-27/100 =
        (s 0*a+s 1*b+s 2*c+s 3*d-27/100*r)/r
      field_simp
    have hcut : cuts s u =
        (27/100)/r^3 * (s 0*s 1*s 2*s 3 * (max (wall s v) 0)^3) := by
      unfold cuts term
      rw [hw,show u 4 = 27/100 by rfl]
      split
      · rename_i h
        rw [max_eq_left (show 0 ≤ wall s v by simpa using (le_div_iff₀ hr).mp h)]
        ring
      · rename_i h
        rw [max_eq_right (le_of_not_ge (fun he => h (div_nonneg he hr.le)))]
        ring
    rw [total,ih,hcut]
    simp only [positiveSum,List.map_cons,List.sum_cons,mul_add,v]

theorem irwin_hall_scaled (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (hn : a^2+b^2+c^2+d^2 = r^2) :
    chartVolume (a/r) (b/r) (c/r) (d/r) =
      r * positiveSum (allSigns.map liftI) (row a b c d (27/100*r)) / (48*a*b*c*d) := by
  have h : (a/r)^2+(b/r)^2+(c/r)^2+(d/r)^2 = 1 := by
    field_simp
    linarith
  rw [chart_signed _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) h]
  unfold signedValue
  rw [scaled_total _ _ _ _ _ _ hr]
  field_simp

#print axioms irwin_hall_scaled
end
end Cube4Maximum
