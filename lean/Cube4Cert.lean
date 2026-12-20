import Spec
import Cert
import Bridge

/-!
# Cube4Cert — Compatibility Re-Export Wrapper

This module re-exports the 3-layer pure-Std Lean 4 certificate:
- `Spec.lean`   (frozen definitions: `sliceNumIH`, `Cube4SliceVol14`, `e1234`, `twoDLowSq`, `Chamber14Strict`, `Conj3CounterexampleStatement`)
- `Cert.lean`   (exact integer witness arithmetic & `decide`-checked inequalities)
- `Bridge.lean` (`conj3_disproved : Cube4.Spec.ExistsConj3Counterexample`)

Negative controls live separately in `TamperTest.lean` (expected to FAIL compilation).
Build all layers cleanly with a Lake workspace outside the repository (e.g. `/tmp/cube4_build/`).
-/

namespace Cube4Cert

theorem conjecture3_disproved : Cube4.Spec.ExistsConj3Counterexample :=
  Cube4.Bridge.conj3_disproved

end Cube4Cert
