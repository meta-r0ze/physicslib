import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Flavor constants and numerical enclosures

This module owns the mathematical golden ratio `φ` and certified numerical
enclosures for `π` and `√5`. These enclosures are proved, not measured inputs.
Measured PDG/NuFIT comparisons live in `E8PConstants.FlavorPulls`, which is **not**
imported by the CKM/PMNS derivation modules.

`φ` itself is derived (`GoldenGeometry.pentagon_ratio_eq_phi`, `SixHundredCell`). It enters the
geometric Jarlskog comparison (`CKM.pm3J`); the solar angle no longer uses it (`ConductionRule`).
-/

noncomputable section
namespace ParticleAction.Transfer.FlavorConstants

/-- The golden ratio; GoldenGeometry derives it from the positive pentagon ratio. -/
def φ : ℝ := (1 + Real.sqrt 5) / 2

lemma pi_b : (3.14159265358979 : ℝ) < Real.pi ∧ Real.pi < 3.1415926535898 :=
  ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

lemma sqrt5_b : (2.2360679 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2360680 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  constructor <;> nlinarith

end ParticleAction.Transfer.FlavorConstants
