import E8Constants.SectorRepair
import E8Constants.VevAccounting
import E8Constants.EventStiffness

/-!
# Calibration of the VEV handoff

Under the event calibration `toll·m = 1/(4πα N_sys)`, the handoff reads
`α⁻¹ = 4π · N_sys · (toll·m)`. Each interface slot costs one repair of the
footprint over the full solid angle in units of the electron's one repair
(`RootRepairRule.electron_one_event`). The wire-share comparison is in
`E8PConstants.VevWindow`.
-/

noncomputable section
namespace E8Constants.VevHandoff
open E8Constants ElectroweakE8 CertifiedConstants ElectroweakBounds VevAccounting

theorem handoff_is_footprint_repair {toll : ℝ} {m : ℕ} (hα : 0 < α)
    (hcal : toll * m = 1 / (4 * Real.pi * α * footprint)) :
    1 / α = 4 * Real.pi * footprint * (toll * m) := by
  have hf : (0 : ℝ) < footprint := by norm_num [footprint, overhead]
  rw [hcal]; field_simp

/-- The anchor, reference doublet and both gauge links have the
same event count under factor repair. This does not identify the
event price with a physical time or an error magnitude. -/
theorem reference_length :
    RootRepairRule.repairs .e = RootRepairRule.repairs .L ∧
    RootRepairRule.repairs .L = SectorRepair.repairsOf 1 2 ∧
    SectorRepair.repairsOf 1 2 = SectorRepair.repairsOf 1 3 ∧
    SectorRepair.repairsOf 1 2 = SectorRepair.repairsOf 1 1 ∧
    SectorRepair.repairsOf 1 2 = 1 := by
  exact ⟨rfl, rfl, SectorRepair.scalar_matches_gauge.2,
    SectorRepair.scalar_one.trans SectorRepair.gauge_link_one.2.2.symm, SectorRepair.scalar_one⟩

/-- The event-calibrated handoff therefore prices one reference repair.
Other readout conventions need their own calibration. -/
theorem one_repair_handoff {toll : ℝ} (hα : 0 < α)
    (hcal : toll * RootRepairRule.repairs .L = 1 / (4 * Real.pi * α * footprint)) :
    1 / α = 4 * Real.pi * footprint * toll := by
  have h := handoff_is_footprint_repair hα hcal
  rwa [reference_length.2.1, SectorRepair.scalar_one, Nat.cast_one, mul_one] at h

/-- Summed doublet sampling and one ledger event have distinct
calibrated action units even at the same coupling and footprint.
Identifying their raw prices would contradict positivity. -/
theorem calibration_units {α event summed : ℝ} (hα : 0 < α)
    (he : event = 1 / (4 * Real.pi * α * footprint))
    (hs : summed = 1 / (2 * Real.pi * α * footprint)) :
    summed = 2 * event ∧ summed ≠ event := by
  have hf : (0 : ℝ) < footprint := by norm_num [footprint, overhead]
  have hp : 0 < event := by rw [he]; positivity
  have h : summed = 2 * event := by rw [he,hs]; field_simp; ring
  exact ⟨h, by linarith⟩

end E8Constants.VevHandoff
