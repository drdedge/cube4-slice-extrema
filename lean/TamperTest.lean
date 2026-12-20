import Spec
import Cert

/-!
# Cube4.TamperTest — Negative Control (MUST FAIL TO COMPILE)

This file is NOT part of the certificate and MUST NOT be imported by `Bridge.lean`
or `Cube4Cert.lean`. Compiling it with `lean` MUST exit with a nonzero status code,
confirming that the Lean kernel rejects:
1. A mutated witness coordinate off the unit sphere (`wA4 + 1`).
2. A zero-gap claim (`gap = 0` rejected by strict `>`).
3. A mutated threshold slightly above the true volume (`wVolNum + 1`).
4. A point outside Chamber 14 (`wT = 499`, violating `a₁+a₂-a₃-a₄ = 500 < t`).
-/

namespace Cube4.TamperTest

open Cube4.Spec
open Cube4.Cert

-- Tamper 1: perturbed witness coordinate violates unit sphere.
theorem tamper_off_sphere :
    OnUnitSphere wA1 wA2 wA3 (wA4 + 1) wZ := by
  unfold OnUnitSphere; decide

-- Tamper 2: strict > rejects exact tie (gap == 0).
theorem tamper_gap_zero :
    wVolNum * wVolDen > wVolNum * wVolDen := by
  decide

-- Tamper 3: claiming volume strictly beats (wVolNum + 1)/wVolDen fails.
theorem tamper_tightened_opt :
    wVolNum * wVolDen > (wVolNum + 1) * wVolDen := by
  decide

-- Tamper 4: t = 499 fails strict Chamber 14 lower wall (500 < t).
theorem tamper_outside_chamber14 :
    Chamber14Strict wA1 wA2 wA3 wA4 499 := by
  unfold Chamber14Strict; decide

end Cube4.TamperTest
