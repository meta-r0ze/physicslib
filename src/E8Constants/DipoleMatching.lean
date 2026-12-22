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

/-- Phase calibration in the bulk. PM-1 §6 prices a temporal
transfer. The receiver trial rate and phase kick require a separate
law. The electron sums fractional visits over an entire refresh. -/
theorem phase_per_crossing_iff (toll : ℝ) (m : ℕ) (W : ℝ) (r G : ℕ → ℝ)
    (htail : Tendsto (fun n => r n * G n) atTop (𝓝 (1 / (4 * Real.pi)))) :
    Tendsto (fun n => r n * (irResponse toll m W * G n)) atTop
      (𝓝 E8Substrate.causalCoupling) ↔ matching_frontier toll m W := by
  rw [← dipole_matching_iff toll m W r G htail, admittance_eq_inv_index]
  simp only [neg_mul, mul_neg, neg_neg]

/-- Serial survival with conditional success κ at each of n steps
vanishes at large depth. This differs from conserved static cut flux. -/
theorem serial_loss :
    Tendsto (fun n : ℕ => E8Substrate.causalCoupling ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one E8Substrate.causalCoupling_bounds.1.le
    E8Substrate.causalCoupling_bounds.2

/-- If the interaction phase is the mean additive receiver kick,
calibration fixes only attempts per crossing times radians per success.
Neither factor is separately determined by the static experiment. -/
theorem receiver_matching_iff (toll : ℝ) (m : ℕ) (W : ℝ) (r G : ℕ → ℝ)
    (attempts kick : ℝ)
    (htail : Tendsto (fun n => r n * G n) atTop (𝓝 (1 / (4 * Real.pi))))
    (hread : Tendsto (fun n => r n * (irResponse toll m W * G n)) atTop
      (𝓝 (attempts * E8Substrate.causalCoupling * kick))) :
    matching_frontier toll m W ↔ attempts * kick = 1 := by
  rw [← phase_per_crossing_iff toll m W r G htail]
  constructor
  · intro h
    apply mul_right_cancel₀ E8Substrate.causalCoupling_bounds.1.ne'
    rw [one_mul, mul_right_comm]
    exact tendsto_nhds_unique hread h
  · intro h
    rwa [mul_right_comm attempts, h, one_mul] at hread

/-- **The event price of the field is then an output**: `toll·m·W = Z_geo/(4π)`. -/
theorem event_price_of_crossing (toll : ℝ) (m : ℕ) (W : ℝ) (h : toll * m * W ≠ 0) (r G : ℕ → ℝ)
    (htail : Tendsto (fun n => r n * G n) atTop (𝓝 (1 / (4 * Real.pi))))
    (hcross : Tendsto (fun n => r n * (irResponse toll m W * G n)) atTop
      (𝓝 E8Substrate.causalCoupling)) :
    toll * m * W = E8Substrate.geometricIndex / (4 * Real.pi) :=
  (matching_frontier_iff_event_product toll m W h).mp
    ((phase_per_crossing_iff toll m W r G htail).mp hcross)

end E8Constants.ResponseMatching
