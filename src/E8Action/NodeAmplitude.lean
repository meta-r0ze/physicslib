import E8Action.KronReduction
import E8Action.CompositeSchur
import E8Action.ReferenceDetuning

/-!
# Conditional equal-leg node admittance
`node_series`, `node_kron` and `node_amplitude_value` prove scalar equal-leg
network identities. A floating two-leg network has admittance alpha/2. Reading
that as kappa/K requires a direct-edge normalization, an admitted restoring
process, its boundary condition, and a common event-duration and update law.
None is selected by the scalar identity. `ReferenceNodeBoundary` distinguishes
floating from clamped ports. The retired carrier-ratio route reported both accounts without
identifying either admittance with a Hamiltonian carrier rate.
-/

namespace E8Action.NodeAmplitude

/-- **Two node legs of admittance `α` in series give `α/2`.** -/
theorem node_series (α : ℝ) : 1 / (1 / α + 1 / α) = α / 2 := by
  have h : (1 : ℝ) / α + 1 / α = 2 / α := by ring
  rw [h, one_div_div]

/-- **The same from Kron reduction of the node** (`E8Action.KronReduction.kron_two`). -/
theorem node_kron (α : ℝ) (hα : 0 < α) : (-α) * (-α) / (0 - (α + α)) = -(α / 2) := by
  rw [E8Action.KronReduction.kron_two α α hα hα, node_series α]

/-- **In units of the vector edge (`K = 1`), with `α = 1/Z`: `k = 1/(2Z)`.** -/
theorem node_amplitude_value (Z : ℝ) (_hZ : 0 < Z) : 1 / (1 / (1 / Z) + 1 / (1 / Z)) = 1 / (2 * Z) := by
  rw [node_series (1 / Z)]; ring

end E8Action.NodeAmplitude
