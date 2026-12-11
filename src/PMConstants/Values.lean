import PMConstants.CurrentConstants
import PMConstants.ElectroweakE8
import PMConstants.ElectroweakBounds
import PMConstants.JointConstants
import PMConstants.WMassTest
import PMConstants.GaugeLedgers
import PMConstants.GaugeSpectrum
import PMConstants.GaugeTraceNormalization
import PMConstants.GeneratorNormalization
import PMConstants.PlanckReadout
import PMConstants.GravityAccounting
import PMConstants.ColourChannels
import PMConstants.ContentWeight
import PMConstants.Depth
import PMConstants.Bulk
import PMConstants.ReadoutAccounting
import PMConstants.SharedReference
import PMConstants.TableConsequences
import PMConstants.ResourceLedger
import PMConstants.ScalarSector
import PMConstants.LinkGapLaw
import PMConstants.StrongLedgerTest
import PMConstants.Partition
import PMConstants.VevEntry
import PMConstants.VevCorrections
import PMConstants.VevBoundary
import PMConstants.VevReadout
import PMConstants.BoundaryStorage
import PMConstants.StrongLedgerBounds
import PMConstants.StableReadout
import PMConstants.InterfaceCorrection
import PMConstants.WalkTrials
import PMConstants.BudgetReadout
import PMConstants.TangentResponse
import PMConstants.GaugeWalkBudget
import PMConstants.CoherentBudget
import PMConstants.RepairBudget
import PMConstants.RegulatoryLabels
import PMConstants.RegulatoryMaximin
import PMConstants.ReferenceDirections
import PMConstants.PersistenceClosures
import PMConstants.CertifiedConstants

/-!
# PMConstants canonical values

Single source for the dimensionless constants and derived electroweak quantities
used by later papers, mirroring `PMSubstrate.E8Values`. Downstream code should
import this module instead of reaching into `CertifiedConstants`,
`CurrentConstants`, `ElectroweakE8`, `ElectroweakBounds` or `JointConstants`
directly.

* `alpha`, `strong`, `weakFraction`, `scalar`, `electronYukawa` are the current
  manuscript values (`CurrentConstants`).
* `vev`, `higgsMass`, `fermi`, `weakSquared`, `hyperchargeSquared`,
  `strongSquared` are the `ElectroweakE8` allocation-law consequences evaluated
  on the canonical `alpha`.
* `electronGeV` is the dimensionful mass-unit anchor (experimental input).

The non-current formulas (`CertifiedConstants.strongCoupling`,
`ElectroweakE8.electronYukawa`) are deliberately **not** re-exported under these
names; keep using them only for regression/exclusion work.

Entry point: `Values.current_snapshot` for the dimensionless values, with the
individual `*_bounds` re-exported for direct use.

The second half of the module re-exports the gauge, gravity, readout and ledger names that `e8p`
reports, so the reporter reads this module alone and never a `PMConstants` internal.
-/

noncomputable section
namespace PMConstants.Values
open PMConstants

/-- Current fine-structure constant `α`. -/
abbrev alpha : ℝ := PMSubstrate.causalCoupling
/-- Current strong coupling `α_s`. -/
abbrev strong : ℝ := CurrentConstants.strong
/-- Current on-shell weak fraction `sin²θ_W`. -/
abbrev weakFraction : ℝ := CurrentConstants.weakFraction
/-- Current scalar quartic `λ`. -/
abbrev scalar : ℝ := CurrentConstants.scalar
/-- Current electron Yukawa `y_e`. -/
abbrev electronYukawa : ℝ := CurrentConstants.electronYukawa

/-- Dimensionful electron-mass anchor in GeV (comparison input, not E8-derived). -/
abbrev electronGeV : ℝ := ElectroweakBounds.electronGeV

/-- The anchor as the substrate's SI electron mass, for unfolding downstream. -/
theorem electronGeV_eq : electronGeV = PMSubstrate.SIUnits.electronMassGeV := rfl

/-- VEV from the canonical `alpha`, in `me` units. -/
abbrev vev (me : ℝ) : ℝ := ElectroweakE8.vev alpha me
/-- Higgs mass from the canonical `alpha`, in `me` units. -/
abbrev higgsMass (me : ℝ) : ℝ := ElectroweakE8.higgsMass alpha me
/-- Fermi constant from the canonical `alpha`. -/
abbrev fermi (me : ℝ) : ℝ := ElectroweakE8.fermi alpha me

/-- Convert the GeV reading of the Fermi constant to inverse squared electron units. -/
theorem fermi_electronUnit : fermi electronGeV * electronGeV ^ 2 = fermi 1 := by
  have hme : electronGeV ≠ 0 := by
    norm_num [electronGeV_eq, PMSubstrate.SIUnits.electronMassGeV,
      PMSubstrate.SIUnits.electronMassMeV]
  change ElectroweakE8.fermi alpha electronGeV * electronGeV ^ 2 = ElectroweakE8.fermi alpha 1
  simp only [ElectroweakE8.fermi, ElectroweakE8.vev, mul_one, mul_pow]
  rw [← mul_assoc, div_mul_eq_mul_div]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hme)
/-- Weak squared coupling `g_W²`. -/
abbrev weakSquared : ℝ := ElectroweakE8.weakSquared alpha
/-- Hypercharge squared coupling `g_Y²`. -/
abbrev hyperchargeSquared : ℝ := ElectroweakE8.hyperchargeSquared alpha
/-- Strong squared coupling `g_3²`. -/
abbrev strongSquared : ℝ := ElectroweakE8.strongSquared alpha

/-- The one checked entry point for the current dimensionless values. -/
alias current_snapshot := CurrentConstants.current_snapshot

alias alpha_bounds := CertifiedConstants.alpha_bounds
alias strong_bounds := CurrentConstants.strong_bounds
alias electron_bounds := CurrentConstants.electron_bounds

/-- Bounds for the derived electroweak quantities (from `ElectroweakBounds`),
re-exported so downstream papers depend on `Values` alone. -/
alias vev_bounds := ElectroweakBounds.vev_bounds
alias higgs_bounds := ElectroweakBounds.higgs_bounds
alias fermi_bounds := ElectroweakBounds.fermi_bounds
alias weak_squared_bounds := ElectroweakBounds.weak_squared_bounds
alias hypercharge_squared_bounds := ElectroweakBounds.hypercharge_squared_bounds
alias strong_squared_bounds := ElectroweakBounds.strong_squared_bounds
alias vev_ratio_bounds := JointConstants.vev_ratio_bounds

/-! ## Reported names

These are the `PMConstants` results `e8p` reports. They are re-exported here so the reporter
imports `Values` alone. -/

export PMConstants.ElectroweakBounds (coupling_bounds w_mass_bounds z_mass_bounds pi_bounds)
export PMConstants.ElectroweakE8 (vevRatio)
export PMConstants.WMassTest (wMass ratio_bounds)
export PMConstants.GaugeSpectrum (wMassSquared zMassSquared)
export PMConstants.GaugeLedgers (reqY ledger hyper_value)
export PMConstants.GaugeTraceNormalization (rawMixing raw_mixing_exact)
export PMConstants.GeneratorNormalization (mixing trace_form_gives_raw charge_units_give_effective)
export PMConstants.PlanckReadout (planckMass planckMass_bounds)
export PMConstants.JointConstants (electronClosureRatio electron_closure_bounds sqrt_two_bounds)
export PMConstants.GravityAccounting (residual_tight_bounds channels_as_frame)
export PMConstants.Depth (gravity)
export PMConstants.ColourChannels (colourLedger colour_ledger strong_from_channels)
export PMConstants.ColourCount (root_count positive_roots link_triangles)
export PMConstants.GaugeStiffness (strongWorkload)
export PMConstants.ContentWeight (chi footprintW colourW extensive_strong)
export PMConstants.ReadoutAccounting (rawWMass selectedWeights)
export PMConstants.SharedReference (quarkWMass ReferenceLayout)
export PMConstants.TableConsequences (Premises)
export PMConstants.ScalarSector (higgsSq lambda_insensitive)
export PMConstants.LinkGapLaw (kappa_cost_light kappa_amp_light gapA_event_priced)
export PMConstants (footprint overhead)
export PMConstants.StrongLedgerTest (ledgerCoupling alpha_footprint_bounds ledger_twelve ledger_separation)
export PMAction.WallDispersion (lightGapSq rr)
export PMConstants.VevEntry (link_kappa_neg economy_law_A)
export PMConstants.VevCorrections (V Y x V_bounds Y_val x_bounds)


export PMConstants.ColourChannels (coloured_channels)
export PMConstants.VevReadout (residual_series exact_net_is_identity)
export PMConstants.PersistenceClosures (one_repair)
export PMConstants.ReferenceDirections
  (RepairDisplacement gen gen_hermitian_traceless displacement fixes_iff
    displacement_surjective displacement_dim generator_dim)
export PMConstants.RegulatoryMaximin (min_gain_le maximin_attained maximin_forces_equal full_restore_trace)
export PMConstants.RegulatoryLabels
  (Label Hop deviation regulate hopThrough indicator_deviation missing_label_fails
    restores_iff label_count joint_count)
export PMConstants.RepairBudget (drift_covers_neighborhood ExactRepair repair_gain witness)
export PMConstants.CoherentBudget
  (Modes displacement_reference displacement_input prepare update observe exact coherent_repair)
export PMConstants.GaugeWalkBudget
  (packet swap_controls prepare run liveOf observe run_embedded liveOf_embedded exact
    gauge_repair repair_covariant payload_faithful)
export PMConstants.TangentResponse
  (tangent_nsq drift_response real_family_total complex_basis_total)
export PMConstants.BudgetReadout
  (repair_derivative_id id_split readout_of_identity budget_readout trace_is_readout
    record_at_least_three budget_normalization_free)
export PMConstants.WalkTrials (maintained_exactly preparation_in_direction_units)
export PMConstants.InterfaceCorrection (deltaR deltaR_decomposition)
export PMConstants.StableReadout
  (invRun stationary_iff abelian_stationary_iff colour_never_stationary anchor_is_Z)
export PMConstants.StrongLedgerBounds (ledgerStrong ledger_strong_squared)
export PMConstants.ResourceLedger
  (ledger ledger_shared ledger_per_channel colourBulk activeBoundary colouredSet activeSet
    coloured_card active_card Res weight su2_ledger colour_ledger_rule footprint15)

end PMConstants.Values
