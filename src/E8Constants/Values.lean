import E8Constants.CurrentConstants
import E8Constants.ElectroweakE8
import E8Constants.ElectroweakBounds
import E8Constants.JointConstants
import E8Constants.WMassTest
import E8Constants.GaugeLedgers
import E8Constants.GaugeSpectrum
import E8Constants.GaugeTraceNormalization
import E8Constants.GeneratorNormalization
import E8Constants.PlanckReadout
import E8Constants.GravityAccounting
import E8Constants.ColourChannels
import E8Constants.ContentWeight
import E8Constants.Depth
import E8Constants.Bulk
import E8Constants.ReadoutAccounting
import E8Constants.SharedReference
import E8Constants.TableConsequences
import E8Constants.ResourceLedger
import E8Constants.ScalarSector
import E8Constants.LinkGapLaw
import E8Constants.StrongLedgerTest
import E8Constants.Partition
import E8Constants.VevEntry
import E8Constants.VevCorrections
import E8Constants.VevBoundary
import E8Constants.VevReadout
import E8Constants.BoundaryStorage
import E8Constants.RegulatoryMaximin
import E8Constants.RegulatoryLabels
import E8Constants.RepairBudget
import E8Constants.CoherentBudget
import E8Constants.GaugeWalkBudget
import E8Constants.TangentResponse
import E8Constants.BudgetReadout
import E8Constants.WalkTrials
import E8Constants.InterfaceCorrection
import E8Constants.StableReadout
import E8Constants.StrongLedgerBounds
import E8Constants.ReferenceDirections
import E8Constants.PersistenceClosures
import E8Constants.CertifiedConstants

/-!
# E8Constants canonical values

Single source for the dimensionless constants and derived electroweak quantities
used by later papers, mirroring `E8Substrate.E8Values`. Downstream code should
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
reports, so the reporter reads this module alone and never a `E8Constants` internal.
-/

noncomputable section
namespace E8Constants.Values
open E8Constants

/-- Current fine-structure constant `α`. -/
abbrev alpha : ℝ := E8Substrate.causalCoupling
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
theorem electronGeV_eq : electronGeV = E8Substrate.SIUnits.electronMassGeV := rfl

/-- VEV from the canonical `alpha`, in `me` units. -/
abbrev vev (me : ℝ) : ℝ := ElectroweakE8.vev alpha me
/-- Higgs mass from the canonical `alpha`, in `me` units. -/
abbrev higgsMass (me : ℝ) : ℝ := ElectroweakE8.higgsMass alpha me
/-- Fermi constant from the canonical `alpha`. -/
abbrev fermi (me : ℝ) : ℝ := ElectroweakE8.fermi alpha me

/-- Convert the GeV reading of the Fermi constant to inverse squared electron units. -/
theorem fermi_electronUnit : fermi electronGeV * electronGeV ^ 2 = fermi 1 := by
  have hme : electronGeV ≠ 0 := by
    norm_num [electronGeV_eq, E8Substrate.SIUnits.electronMassGeV,
      E8Substrate.SIUnits.electronMassMeV]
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

These are the `E8Constants` results `e8p` reports. They are re-exported here so the reporter
imports `Values` alone. -/

export E8Constants.ElectroweakBounds (coupling_bounds w_mass_bounds z_mass_bounds pi_bounds)
export E8Constants.ElectroweakE8 (vevRatio)
export E8Constants.WMassTest (wMass ratio_bounds)
export E8Constants.GaugeSpectrum (wMassSquared zMassSquared)
export E8Constants.GaugeLedgers (reqY ledger hyper_value)
export E8Constants.GaugeTraceNormalization (rawMixing raw_mixing_exact)
export E8Constants.GeneratorNormalization (mixing trace_form_gives_raw charge_units_give_effective)
export E8Constants.PlanckReadout (planckMass planckMass_bounds)
export E8Constants.JointConstants (electronClosureRatio electron_closure_bounds sqrt_two_bounds)
export E8Constants.GravityAccounting (residual_tight_bounds channels_as_frame)
export E8Constants.Depth (gravity)
export E8Constants.ColourChannels (colourLedger colour_ledger strong_from_channels)
export E8Constants.ColourCount (root_count positive_roots link_triangles)
export E8Constants.GaugeStiffness (strongWorkload)
export E8Constants.ContentWeight (chi footprintW colourW extensive_strong)
export E8Constants.ReadoutAccounting (rawWMass selectedWeights)
export E8Constants.SharedReference (quarkWMass ReferenceLayout)
export E8Constants.TableConsequences (Premises)
export E8Constants.ScalarSector (higgsSq lambda_insensitive)
export E8Constants.LinkGapLaw (kappa_cost_light kappa_amp_light gapA_event_priced)
export E8Constants (footprint overhead)
export E8Constants.StrongLedgerTest (ledgerCoupling alpha_footprint_bounds ledger_twelve ledger_separation)
export E8Action.WallDispersion (lightGapSq rr)
export E8Constants.VevEntry (link_kappa_neg economy_law_A)
export E8Constants.VevCorrections (V Y x V_bounds Y_val x_bounds)


export E8Constants.ColourChannels (coloured_channels)
export E8Constants.VevReadout (residual_series exact_net_is_identity)
export E8Constants.PersistenceClosures (one_repair)
export E8Constants.ReferenceDirections (RepairDisplacement)

end E8Constants.Values
