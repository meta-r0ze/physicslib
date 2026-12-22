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

/-- **The phase of a static pair counts crossings.** At separation `r` the pair's energy is
`g₂/(4πr)`. Over `T` ticks its phase is `T/r` crossings times `g₂/(4π)`, so the phase per crossing
does not depend on the separation or on the length of a refresh. -/
theorem phase_eq_crossings (g₂ T r : ℝ) :
    T * (g₂ * (1 / (4 * Real.pi * r))) = (T / r) * (g₂ / (4 * Real.pi)) := by
  ring

/-- **The electric calibration is one statement about crossings**: over the `r` ticks light needs to
cross between two distant unit charges, the pair gains the phase `κ = 1/Z_geo`.

Reading. PM-1's Network Admittance Postulate makes `κ` the chance that a transfer to the next node
succeeds. Take one crossing between the two charges as one such transfer: then `κ` is the expected
number of exchange events per crossing. One event is one radian, the electron's unit
(ParticleConstants `serial_priced_unit`). That a crossing is one transfer is the open step. The
statement needs no `4π`, footprint or event price for the field. -/
theorem phase_per_crossing_iff (toll : ℝ) (m : ℕ) (W : ℝ) (r G : ℕ → ℝ)
    (htail : Tendsto (fun n => r n * G n) atTop (𝓝 (1 / (4 * Real.pi)))) :
    Tendsto (fun n => r n * (irResponse toll m W * G n)) atTop
      (𝓝 E8Substrate.causalCoupling) ↔ matching_frontier toll m W := by
  rw [← dipole_matching_iff toll m W r G htail, admittance_eq_inv_index]
  simp only [neg_mul, mul_neg, neg_neg]

/-- **The event price of the field is then an output**: `toll·m·W = Z_geo/(4π)`. -/
theorem event_price_of_crossing (toll : ℝ) (m : ℕ) (W : ℝ) (h : toll * m * W ≠ 0) (r G : ℕ → ℝ)
    (htail : Tendsto (fun n => r n * G n) atTop (𝓝 (1 / (4 * Real.pi))))
    (hcross : Tendsto (fun n => r n * (irResponse toll m W * G n)) atTop
      (𝓝 E8Substrate.causalCoupling)) :
    toll * m * W = E8Substrate.geometricIndex / (4 * Real.pi) :=
  (matching_frontier_iff_event_product toll m W h).mp
    ((phase_per_crossing_iff toll m W r G htail).mp hcross)

end E8Constants.ResponseMatching
