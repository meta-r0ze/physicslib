import E8Action.DipoleProbe
import E8Constants.ResponseMatching

/-! ## The operational meaning of electric calibration
Take a sequence of normalized dipole probes. The Green tail must
be established for the actual distance, Laplacian and large-volume
limit. The inverse index is not used to define the field. -/
namespace E8Constants.ResponseMatching
open Filter Topology

/-- With a rationalized unit Green tail, the coefficient of attraction
is the admittance precisely under the existing matching frontier. -/
theorem dipole_matching_iff (toll : ℝ) (m : ℕ) (W : ℝ) (r G : ℕ → ℝ)
    (htail : Tendsto (fun n => r n * G n) atTop (𝓝 (1 / (4 * Real.pi)))) :
    Tendsto (fun n => -r n * (-irResponse toll m W * G n)) atTop
      (𝓝 (1 / E8Substrate.geometricIndex)) ↔ matching_frontier toll m W := by
  have h := E8Action.CoulombKernel.attraction_limit (irResponse toll m W) _ r G htail
  rw [matching_frontier_iff_admittance,admittance_eq_inv_index]
  have hp : 4 * Real.pi ≠ 0 := by positivity
  constructor
  · intro h'
    have he := tendsto_nhds_unique h h'
    rw [← mul_div_assoc,mul_one,div_eq_iff hp] at he
    exact he.trans (mul_comm _ _)
  · intro he
    rw [he] at h ⊢
    convert h using 2
    field_simp

end E8Constants.ResponseMatching
