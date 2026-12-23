import ParticleTransitions.ContinuumPair

/-!
# First step of the phase-space construction: the angular surface area

`MuonRate` and `ContinuumPair` use the angular weight `4π`. This module derives that weight from an actual iterated
integral over the direction sphere in the `(z = cos θ, φ)` coordinates, and shows
the normalized uniform average of a constant is one. It is the first concrete
step toward constructing the phase-space measure (Review Part A1). The
genuine spherical change of variables is now in `ParticleTransitions.PolarMeasure`
(`integral_radial_three`, `sphere_area_three`), using Mathlib's polar decomposition
`MeasureTheory.integral_fun_norm_addHaar`; the energy-shell reduction and the three-body
factorization are now `PairShell.shell_integral` and `PairSphere.shell_tensor_normalized`.

* `solidAngle_one` — `∫_{z∈[−1,1]} ∫_{φ∈[0,2π]} 1 = 4π`, the unit-sphere area.
* `average_one` — the normalized uniform angular average of `1` is `1`.
* `MuonRate.electron_measure` — the massless radial measure `E/(4π²)` follows from
  `4π` and `p = E`, matching `MuonRate.electron_measure`.
-/

noncomputable section
namespace ParticleTransitions.PhaseSpace
open intervalIntegral

/-- **The unit direction sphere has area `4π`** in the `(z, φ)` coordinates. -/
theorem solidAngle_one : ContinuumPair.solidAngle (fun _ _ => (1 : ℝ)) = 4 * Real.pi := by
  unfold ContinuumPair.solidAngle
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The normalized uniform angular average of a constant is one. -/
theorem average_one :
    (1 / (4 * Real.pi)) * ContinuumPair.solidAngle (fun _ _ => (1 : ℝ)) = 1 := by
  rw [solidAngle_one]
  field_simp

end ParticleTransitions.PhaseSpace
