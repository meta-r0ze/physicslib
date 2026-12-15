import ParticleTransfer.Values
import ParticleSubstrate.Values

/-!
# The flavor measurement pulls (moved from the ParticleTransfer comparison leaf)

The flavor values come from `ParticleTransfer.Values` (`vus`, `vcb`, `vub`, `pmnsSin2`, `q2`).
The conditional serial rate ratios come from `ParticleSubstrate.Values`. The direct measurements
come from PDG 2024 / NuFIT 6.0 (PMNS: normal ordering, IC19 without SK-atm; with SK-atm
`θ₂₃` is in the lower octant, `0.470`, and the model value `0.575` is `6σ` above it). (`vub`/`vcb` carry the convention's names; ParticleAction.Transfer.ExchangeConventions; physical family ordering is open.)
-/

noncomputable section
namespace E8PConstants.FlavorPulls

theorem vus_pull : |(ParticleTransfer.Values.vus - 0.22431) / 0.00085| < 0.2 := by
  have hs := ParticleTransfer.Values.s12_bounds
  have hc := ParticleTransfer.Values.c13_bounds
  have h1 : (0.2243978 : ℝ) < ParticleTransfer.Values.vus := by
    unfold ParticleTransfer.Values.vus; nlinarith [hs.1, hc.1]
  have h2 : ParticleTransfer.Values.vus < (0.2243995 : ℝ) := by
    unfold ParticleTransfer.Values.vus; nlinarith [hs.2, hc.2, hs.1]
  rw [abs_lt]; constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem vcb_pull : |(ParticleTransfer.Values.vcb - 0.0411) / 0.0012| < 0.2 := by
  have h := ParticleTransfer.CKM.vcb_bounds
  unfold ParticleTransfer.Values.vcb
  rw [abs_lt]; constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]

theorem vub_pull :
    -1.1 < (ParticleTransfer.Values.vub - 0.00382) / 0.0002 ∧
      (ParticleTransfer.Values.vub - 0.00382) / 0.0002 < -1.0 := by
  have h := ParticleTransfer.Values.s13_bounds
  unfold ParticleTransfer.Values.vub
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]

/-- The solar value `π/10` against NuFIT 6.0 `0.307(12)`: `+0.6σ`. -/
theorem solar_pull : 0.59 < (ParticleTransfer.Values.pmnsSin2 0 - 0.307) / 0.012 ∧
    (ParticleTransfer.Values.pmnsSin2 0 - 0.307) / 0.012 < 0.60 := by
  have h := ParticleTransfer.Values.pmnsSin2_bounds 0
  simp only [Matrix.cons_val_zero] at h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]

theorem atmos_pull : 1.14 < (ParticleTransfer.Values.pmnsSin2 1 - 0.561) / 0.012 ∧
    (ParticleTransfer.Values.pmnsSin2 1 - 0.561) / 0.012 < 1.16 := by
  have h := ParticleTransfer.Values.pmnsSin2_bounds 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]

theorem reactor_pull : |(ParticleTransfer.Values.pmnsSin2 2 - 0.02195) / 0.00058| < 0.11 := by
  have h := ParticleTransfer.Values.pmnsSin2_bounds 2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  rw [abs_lt]; constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]

/-- Measured first-row sum `0.9984 ± 0.0007` against the dressed (`q² = 515/516`) and undressed
(`1`) first row. This is a benchmark comparison, not an input to any derivation. -/
theorem first_row_deficit_test :
    |ParticleTransfer.Values.q2 - 0.9984| / 0.0007 < 0.49 ∧ 2.28 < |(1 : ℝ) - 0.9984| / 0.0007 := by
  rw [ParticleTransfer.Values.q2_eq]
  constructor
  · rw [abs_of_neg (by norm_num)]; norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num

/-- Comparison only. Both equal-normalization serial rates exceed the
upper end of the first-row wall-leakage diagnostic in the Flavor review.
The diagnostic uses the measured first-row deficit and its stated readout. -/
theorem serial_rate_first_row_comparison :
    (0.12 : ℝ) < ParticleSubstrate.Values.longSerialR ∧
    (0.12 : ℝ) < ParticleSubstrate.Values.shortSerialR := by
  rw [ParticleSubstrate.Values.longSerialR_eq, ParticleSubstrate.Values.shortSerialR_eq]
  norm_num

end E8PConstants.FlavorPulls
