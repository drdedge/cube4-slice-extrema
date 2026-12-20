import Coarea
import SlabMin

namespace Cube4Maximum
open MeasureTheory

theorem volume_slab4 (x : Vector4) (t : ℝ) (hx : unitNormal x) (ht : 0 ≤ t) :
    volume (slabSet x t) = ENNReal.ofReal (slabAt x t) := by
  rw [slab_coarea x t hx ht]
  exact congrArg ENNReal.ofReal
    (intervalIntegral.integral_congr (fun s _ => hausdorff_real x s hx))

theorem volume_slab_zero {n : ℕ} (x : Fin (n+1) → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
    volume (slabSet x 0) = 0 := by
  simp [slab_coarea x 0 hx le_rfl]

theorem ofReal_min_iff {s t : ℝ} {P : Prop} (ht : 0 ≤ t)
    (h : t ≤ s ∧ (s = t ↔ P)) :
    ENNReal.ofReal t ≤ ENNReal.ofReal s ∧ (ENNReal.ofReal s = ENNReal.ofReal t ↔ P) :=
  ⟨ENNReal.ofReal_le_ofReal h.1, (ENNReal.ofReal_eq_ofReal_iff (ht.trans h.1) ht).trans h.2⟩

theorem slab4_min (x : Vector4) (hx : unitNormal x) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ Real.sqrt 2 - 1) :
    ENNReal.ofReal t ≤ volume (slabSet x t) ∧
      (volume (slabSet x t) = ENNReal.ofReal t ↔ orbit x ![1,0,0,0]) := by
  rw [volume_slab4 x t hx ht.le]
  exact ofReal_min_iff ht.le (slab_minimum x hx ht hu)

#print axioms volume_slab4
#print axioms volume_slab_zero
#print axioms slab4_min
end Cube4Maximum
