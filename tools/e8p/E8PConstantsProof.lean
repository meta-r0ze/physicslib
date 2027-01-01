import E8Constants.Values
import HadronConstants.Values
import HadronTransitions.Values
import E8Substrate.Values
import ParticleTransfer.Values
import PMCosmology.Composition
import PMCosmology.Sky.Observer
import PMCosmology.Primordial
import E8PConstants.ParticleAction.LeptonMassPulls
import E8PConstants.E8Constants.WeakMassPulls
import E8PConstants.E8Constants.ReadoutPulls
import E8PConstants.E8Constants.FermionLawPulls
import E8PConstants.E8Constants.StrongLedgerPulls
import E8PConstants.E8Constants.VevFormPulls
import HadronTransitions.PionWidth
import HadronTransitions.KaonWidth
import HadronTransitions.KaonPionRatio
import ParticleAction.Values
import ParticleConstants.Values
import ParticleTransitions.Values
import E8PConstants.E8Substrate.ExperimentalComparison
import E8PConstants.ParticleTransfer.ExperimentalPulls
import E8PConstants.E8Constants.ScalarAccounting
import E8PConstants.ParticleTransfer.FlavorPulls
import E8PConstants.HadronConstants.CompositeMassPulls
import E8PConstants.E8Constants.HyperScope
import AtomSubstrate.Shells
import PMAtoms
import E8PConstants

/-! Build-time certificates for the executable's exact shared catalogue.
This module is a required build dependency of `pm-constants`, but is not
linked into its lightweight runtime. No Real definition is evaluated there. -/
noncomputable section
namespace E8PConstants.ConstantReport
open E8Constants
open E8PConstants

def value : Key → ℝ
  | .inverseAlpha => E8Substrate.geometricIndex
  | .alpha => E8Constants.Values.alpha
  | .overhead => overhead
  | .footprint => footprint
  | .weakFraction => E8Constants.Values.weakFraction
  | .scalar => E8Constants.Values.scalar
  | .scalarToll => scalarStiffnessCost
  | .electronYukawa => E8Constants.Values.electronYukawa
  | .strong => E8Constants.Values.strong
  | .vevRatio => E8Constants.Values.vevRatio E8Constants.Values.alpha
  | .electronMassInput => E8Constants.Values.electronGeV
  | .vev => E8Constants.Values.vev E8Constants.Values.electronGeV
  | .higgsMass => E8Constants.Values.higgsMass E8Constants.Values.electronGeV
  | .fermi => E8Constants.Values.fermi E8Constants.Values.electronGeV
  | .jarlskog => ParticleTransfer.Values.jarlskog
  | .protonRatio => HadronConstants.Values.proton
  | .neutronRatio => HadronConstants.Values.neutron
  | .muonRatio => ParticleConstants.Values.muon
  | .omegaRatio => PMCosmology.Composition.omegaRatio
  | .hubbleAge => PMCosmology.Observer.hubbleAge
  | .deceleration => PMCosmology.Observer.deceleration
  | .wolfLambda => ParticleTransfer.Values.wolfLambda
  | .wolfA => ParticleTransfer.Values.wolfA
  | .wolfRho => ParticleTransfer.Values.wolfRho
  | .wolfEta => ParticleTransfer.Values.wolfEta
  | .sin2Theta12 => ParticleTransfer.Values.pmnsSin2 0
  | .sin2Theta23 => ParticleTransfer.Values.pmnsSin2 1
  | .sin2Theta13 => ParticleTransfer.Values.pmnsSin2 2
  | .pmnsJ => ParticleTransfer.Values.pmnsJarlskog
  | .delta => (E8Substrate.E8Values.Delta : ℝ)
  | .nu => (E8Substrate.E8Values.nu : ℝ)
  | .sigma => (E8Substrate.E8Values.sigma : ℝ)
  | .chi => (E8Substrate.E8Values.chi : ℝ)
  | .dimD => (E8Substrate.E8Values.D : ℝ)
  | .cap => Real.pi * (E8Substrate.E8Values.Delta : ℝ)
  | .mapT => (E8Substrate.E8Values.chi : ℝ)
  | .protocol => -(1 / ((E8Substrate.E8Values.RM : ℝ) - E8Substrate.E8Values.sigma))
  | .governor => -((E8Substrate.E8Values.chi : ℝ) / (E8Substrate.E8Values.Delta : ℝ))
  | .toll => (E8Substrate.E8Values.chi : ℝ) *
      ((E8Substrate.E8Values.RM : ℝ) - E8Substrate.E8Values.sigma) /
      ((E8Substrate.E8Values.N : ℝ)^3 * (E8Substrate.E8Values.sigma : ℝ) *
        (E8Substrate.E8Values.RM : ℝ))
  | .margin => 1 / ((E8Substrate.E8Values.embeddingLoad : ℝ) *
      ((E8Substrate.E8Values.sigma : ℝ) + 1) * (E8Substrate.E8Values.Delta : ℝ)^2)
  | .lIntrinsic => (E8Substrate.E8Values.intrinsicLoad : ℝ)
  | .lEmbed => (E8Substrate.E8Values.embeddingLoad : ℝ)
  | .lSubstrate => (E8Substrate.E8Values.substrateLoad : ℝ)
  | .nSites => (E8Substrate.E8Values.N : ℝ)
  | .rm => (E8Substrate.E8Values.RM : ℝ)
  | .pm3J => ParticleTransfer.Values.jarlskogGeo
  | .msOverMd => ParticleConstants.Values.sOverD
  | .msOverMud => ParticleConstants.Values.sOverMud
  | .muOverMd => ParticleConstants.Values.uOverD
  | .cabibbo => ParticleTransfer.Values.cabibbo
  | .nc => ((E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi : ℕ) : ℝ)
  | .weinbergGut => ((E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi : ℕ) : ℝ) / (2 * (E8Substrate.E8Values.D : ℝ))
  | .alphaG => E8Constants.Values.gravity E8Constants.Values.alpha
  | .boundaryStorage => (E8Substrate.E8Values.chi : ℝ) / ((E8Substrate.E8Values.sigma : ℝ) - E8Substrate.E8Values.chi)
  | .beta0 => E8Constants.beta0 3
  | .pmnsE11 => ParticleTransfer.Values.pmnsEntry 0 0
  | .pmnsE12 => ParticleTransfer.Values.pmnsEntry 0 1
  | .pmnsE13 => ParticleTransfer.Values.pmnsEntry 0 2
  | .pmnsE21 => ParticleTransfer.Values.pmnsEntry 1 0
  | .pmnsE22 => ParticleTransfer.Values.pmnsEntry 1 1
  | .pmnsE23 => ParticleTransfer.Values.pmnsEntry 1 2
  | .pmnsE31 => ParticleTransfer.Values.pmnsEntry 2 0
  | .pmnsE32 => ParticleTransfer.Values.pmnsEntry 2 1
  | .pmnsE33 => ParticleTransfer.Values.pmnsEntry 2 2
  | .tauRatio => ParticleConstants.Values.tau
  | .topRatio => ParticleConstants.Values.top
  | .bOverS => ParticleConstants.Values.bOverS
  | .cOverS => ParticleConstants.Values.cOverS
  | .bOverC => ParticleConstants.Values.bOverC
  | .tauMuOverE => ParticleTransitions.Values.muOverECorrected
  | .tauUniversality => ParticleTransitions.Values.universality
  | .tauBeUndressed => HadronTransitions.TauHadronic.BeUndressed
  | .tauBeDressed => HadronTransitions.TauHadronic.BeDressed
  | .rTauUndressed => HadronTransitions.TauHadronic.RtauUndressed
  | .rTauDressed => HadronTransitions.TauHadronic.RtauDressed
  | .tauLifetimeUndressed => HadronTransitions.TauHadronic.tauLifetimeUndressedSeconds
  | .tauLifetimeDressed => HadronTransitions.TauHadronic.tauLifetimeDressedSeconds
  | .protonRadius => 4 * HadronConstants.CompositeMasses.hbarc / (HadronConstants.Values.proton * HadronConstants.CompositeMasses.me)
  | .pion0MeV => HadronConstants.Values.pion0 * HadronConstants.CompositeMasses.me
  | .kaon0MeV => HadronConstants.Values.kaon0 * HadronConstants.CompositeMasses.me
  | .kaonPlusMeV => HadronConstants.Values.kaonPlus * HadronConstants.CompositeMasses.me
  | .baryonPmJ => PMCosmology.Primordial.baryonRatio ParticleTransfer.Values.jarlskog
  | .baryonPm3J => PMCosmology.Primordial.baryonRatio ParticleTransfer.Values.jarlskogGeo
  | .pionPlusMeV => HadronConstants.Values.pionPlus * HadronConstants.CompositeMasses.me
  | .lambda0MeV => HadronConstants.CompositeTemplate.template HadronSubstrate.Composite.lambda0 * HadronConstants.CompositeMasses.me
  | .gANucleon => HadronTransitions.Values.gA
  | .lambdaMomentCore => HadronConstants.Values.lambdaCore
  | .omegaMomentCore => HadronConstants.Values.omegaCore
  | .fPiMeV => HadronTransitions.Values.pionDecayConstantE8 * HadronConstants.CompositeMasses.me
  | .fKMeV => HadronTransitions.Values.kaonDecayConstantE8 * HadronConstants.CompositeMasses.me
  | .wRatio => Real.sqrt (1 - E8Constants.clockRatio)
  | .gaugeHyper => E8Constants.Values.ledger E8Constants.Values.reqY
  | .gaugeColour => E8Constants.Values.colourLedger
  | .zEq => 1075 * Real.pi
  | .darkRaw => PMCosmology.Composition.darkRatio
  | .cLight => E8Substrate.speedOfLight
  | .vonKlitzing => E8Substrate.vonKlitzing
  | .planckChargeAtt => E8Substrate.planckChargeAttenuation
  | .planckChargeRatio => E8Substrate.planckChargeRatio
  | .planckMass => E8Constants.Values.planckMass
  | .ckmS13 => ParticleTransfer.Values.ckmS13
  | .ckmS23 => ParticleTransfer.Values.ckmS23
  | .ckmVcb => ParticleTransfer.Values.vcb
  | .wMassUnc => Real.sqrt (E8Constants.Values.wMassSquared E8Constants.Values.alpha E8Constants.Values.electronGeV)
  | .zMassUnc => Real.sqrt (E8Constants.Values.zMassSquared E8Constants.Values.alpha E8Constants.Values.electronGeV)
  | .gWeak => Real.sqrt E8Constants.Values.weakSquared
  | .gPrime => Real.sqrt E8Constants.Values.hyperchargeSquared
  | .electronClosure => E8Constants.Values.electronClosureRatio
  | .vud => ParticleTransfer.Values.vud
  | .vudDressed => ParticleTransfer.Values.vudDressed
  | .vtd => ParticleTransfer.Values.vtd
  | .vts => ParticleTransfer.Values.vts
  | .sin2Beta => ParticleTransfer.Values.sin2Beta
  | .neutronSpectralFraction => HadronTransitions.neutronSpectralFraction
  | .muonLifetimeSeconds => ParticleTransitions.Values.muonLifetimeSeconds
  | .neutronLifetimePredicted => HadronTransitions.Values.neutronLifetimeContinuumCompleteSeconds
  | .pionLifetimePredicted => HadronTransitions.Values.pionMuLifetimeSeconds
  | .kaonMuLifetimeSeconds => HadronTransitions.Values.kaonMuLifetimeSeconds
  | .kaonPionRatio => HadronTransitions.Values.kaonPionRatioRadiative
  | .pionFiniteWidth => HadronTransitions.pionFiniteWidth
  | .pionFiniteLifetime => HadronTransitions.pionFiniteLifetime
  | .kaonFiniteWidth => HadronTransitions.kaonFiniteWidth
  | .kaonFiniteLifetime => HadronTransitions.kaonFiniteLifetime
  | .neutralPionFiniteWidth => HadronTransitions.neutralPionFiniteWidth
  | .neutralPionFiniteLifetime => HadronTransitions.neutralPionFiniteLifetime
  | .pionFiniteLifetimeSeconds => HadronTransitions.pionFiniteLifetimeSeconds
  | .kaonFiniteLifetimeSeconds => HadronTransitions.kaonFiniteLifetimeSeconds
  | .neutralPionFiniteLifetimeSeconds => HadronTransitions.Values.neutralPionFiniteLifetimeSeconds
  | .bRes => E8Constants.residual E8Constants.Values.alpha
  | .rydbergEV => PMAtoms.rydbergEV
  | .bohrRadius => PMAtoms.bohrRadiusAngstrom
  | .shell4 => AtomSubstrate.shellCapacity 4
  | .generations => (Fintype.card E8Substrate.Generation : ℝ)

/-- Every runtime row is certified against the named current model definition. -/
theorem catalog_sound (k : Key) : ((bounds k).1 : ℝ) ≤ value k ∧ value k ≤ ((bounds k).2 : ℝ) := by
  cases k with
  | inverseAlpha =>
    have h := E8Substrate.geometricIndex_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | alpha =>
    have h := E8Constants.Values.alpha_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | electronYukawa =>
    have h := E8Constants.Values.electron_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | strong =>
    have h := E8Constants.Values.strong_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | vevRatio =>
    have h := E8Constants.Values.vev_ratio_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | vev =>
    have h := E8Constants.Values.vev_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | higgsMass =>
    have h := E8Constants.Values.higgs_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | fermi =>
    have h := E8Constants.Values.fermi_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | jarlskog =>
    have h := ParticleTransfer.Values.jarlskog_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | protonRatio =>
    have h := HadronConstants.Values.proton_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | neutronRatio =>
    have h := HadronConstants.Values.neutron_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | muonRatio =>
    have h := ParticleConstants.Values.muon_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | omegaRatio =>
    have h := PMCosmology.Composition.omegaRatio_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfLambda =>
    have h := ParticleTransfer.Values.wolfLambda_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfA =>
    have h := ParticleTransfer.Values.wolfA_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfRho =>
    have h := ParticleTransfer.Values.wolfRho_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfEta =>
    have h := ParticleTransfer.Values.wolfEta_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | sin2Theta12 =>
    have h := ParticleTransfer.Values.pmnsSin2_bounds (0 : Fin 3)
    have h1 : (0.314159 : ℝ) < ParticleTransfer.Values.pmnsSin2 (0 : Fin 3) := by simpa using h.1
    have h2 : ParticleTransfer.Values.pmnsSin2 (0 : Fin 3) < (0.314160 : ℝ) := by simpa using h.2
    norm_num [bounds, value]
    exact ⟨by linarith, by linarith⟩
  | sin2Theta23 =>
    have h := ParticleTransfer.Values.pmnsSin2_bounds (1 : Fin 3)
    have h1 : (0.57479 : ℝ) < ParticleTransfer.Values.pmnsSin2 (1 : Fin 3) := by simpa using h.1
    have h2 : ParticleTransfer.Values.pmnsSin2 (1 : Fin 3) < (0.57481 : ℝ) := by simpa using h.2
    norm_num [bounds, value]
    exact ⟨by linarith, by linarith⟩
  | sin2Theta13 =>
    have h := ParticleTransfer.Values.pmnsSin2_bounds (2 : Fin 3)
    have h1 : (0.0218920 : ℝ) < ParticleTransfer.Values.pmnsSin2 (2 : Fin 3) := by simpa using h.1
    have h2 : ParticleTransfer.Values.pmnsSin2 (2 : Fin 3) < (0.0218921 : ℝ) := by simpa using h.2
    norm_num [bounds, value]
    exact ⟨by linarith, by linarith⟩
  | pmnsJ =>
    have h := ParticleTransfer.Values.pmnsJarlskog_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | delta => norm_num [bounds, value, E8Substrate.E8Values.Delta_eq]
  | nu => norm_num [bounds, value, E8Substrate.E8Values.nu_eq]
  | sigma => norm_num [bounds, value, E8Substrate.E8Values.sigma_eq]
  | chi => norm_num [bounds, value, E8Substrate.E8Values.chi_eq]
  | dimD => norm_num [bounds, value, E8Substrate.E8Values.D_eq]
  | cap =>
    have h1 := Real.pi_gt_d20
    have h2 := Real.pi_lt_d20
    norm_num [bounds, value, E8Substrate.E8Values.Delta_eq] at ⊢
    constructor <;> nlinarith
  | mapT => norm_num [bounds, value, E8Substrate.E8Values.chi_eq]
  | protocol => norm_num [bounds, value, E8Substrate.E8Values.RM_eq,
      E8Substrate.E8Values.sigma_eq]
  | governor => norm_num [bounds, value, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.Delta_eq]
  | toll => norm_num [bounds, value, E8Substrate.E8Values.chi_eq,
      E8Substrate.E8Values.RM_eq, E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.N_eq]
  | margin => norm_num [bounds, value, E8Substrate.E8Values.embeddingLoad_eq,
      E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.Delta_eq]
  | lIntrinsic => norm_num [bounds, value, E8Substrate.E8Values.intrinsicLoad_eq]
  | lEmbed => norm_num [bounds, value, E8Substrate.E8Values.embeddingLoad_eq]
  | lSubstrate => norm_num [bounds, value, E8Substrate.E8Values.substrateLoad_eq]
  | nSites => norm_num [bounds, value, E8Substrate.E8Values.N_eq]
  | rm => norm_num [bounds, value, E8Substrate.E8Values.RM_eq]
  | nc => norm_num [bounds, value, E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  | weinbergGut => norm_num [bounds, value, E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.D_eq]
  | boundaryStorage => norm_num [bounds, value, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq]
  | pm3J =>
    have h := ParticleTransfer.Values.jarlskogGeo_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | msOverMd =>
    have h := ParticleConstants.Values.sOverD_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | msOverMud =>
    have h := ParticleConstants.Values.sOverMud_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | muOverMd =>
    have h := ParticleConstants.Values.uOverD_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | cabibbo =>
    have h := ParticleTransfer.Values.cabibbo_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | beta0 => norm_num [bounds, value, E8Constants.beta0]
  | pmnsE11 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 0 0
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE12 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 0 1
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE13 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 0 2
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE21 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 1 0
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE22 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 1 1
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE23 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 1 2
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE31 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 2 0
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE32 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 2 1
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | rydbergEV =>
    have h := PMAtoms.rydbergEV_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | bohrRadius =>
    have h := PMAtoms.bohrRadius_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | shell4 =>
    have h := AtomSubstrate.shell_capacities
    norm_num [bounds, value] at h ⊢
    exact ⟨h.2.2.2.le, h.2.2.2.le⟩
  | generations => norm_num [bounds, value, E8Substrate.Generation.card]
  | vud =>
    have h := ParticleTransfer.Values.vud_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | vtd =>
    have h := ParticleTransfer.Values.vtd_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | vts =>
    have h := ParticleTransfer.Values.vts_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | sin2Beta =>
    have h := ParticleTransfer.Values.sin2Beta_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | vudDressed =>
    have h := ParticleTransfer.Values.vudDressed_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronSpectralFraction =>
    have h := HadronTransitions.neutronSpectralFraction_bounds_weighted
    norm_num [bounds, value] at h ⊢
    exact h
  | muonLifetimeSeconds =>
    have h := ParticleTransitions.Values.muonLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronLifetimePredicted =>
    have h := HadronTransitions.Values.neutronLifetimeContinuumCompleteSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionLifetimePredicted =>
    have h := HadronTransitions.Values.pionMuLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonMuLifetimeSeconds =>
    have h := HadronTransitions.Values.kaonMuLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonPionRatio =>
    have h := HadronTransitions.Values.kaonPionRatioRadiative_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteWidth =>
    have h := HadronTransitions.pionFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteLifetime =>
    have h := HadronTransitions.pionFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteWidth =>
    have h := HadronTransitions.kaonFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteLifetime =>
    have h := HadronTransitions.kaonFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteWidth =>
    have h := HadronTransitions.neutralPionFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteLifetime =>
    have h := HadronTransitions.neutralPionFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteLifetimeSeconds =>
    have h := HadronTransitions.pionFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteLifetimeSeconds =>
    have h := HadronTransitions.kaonFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteLifetimeSeconds =>
    have h := HadronTransitions.Values.neutralPionFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | bRes =>
    have h := E8Constants.Values.residual_tight_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | wMassUnc =>
    have h := E8Constants.Values.w_mass_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | zMassUnc =>
    have h := E8Constants.Values.z_mass_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | gWeak =>
    have h := E8Constants.Values.coupling_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.1.le, h.1.2.le⟩
  | gPrime =>
    have h := E8Constants.Values.coupling_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.2.1.1.le, h.2.1.2.le⟩
  | electronClosure =>
    have h := E8Constants.Values.electron_closure_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | cLight => norm_num [bounds, value, E8Substrate.speedOfLight]
  | vonKlitzing =>
    have h := E8Substrate.vonKlitzing_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | planckChargeAtt =>
    have h := E8Substrate.planckChargeAttenuation_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | planckChargeRatio =>
    have h := E8Substrate.planckChargeRatio_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | planckMass =>
    have h := E8Constants.Values.planckMass_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | ckmS13 =>
    have h := ParticleTransfer.Values.ckmS13_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | ckmS23 =>
    have h := ParticleTransfer.Values.ckmS23_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | ckmVcb =>
    have h := ParticleTransfer.Values.vcb_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | gaugeHyper =>
    have h : E8Constants.Values.ledger E8Constants.Values.reqY = 6446/43 := by
      rw [E8Constants.Values.hyper_value]; norm_num [E8Constants.overhead]
    simp only [value]; rw [h]; norm_num [bounds]
  | gaugeColour =>
    simp [bounds, value, E8Constants.Values.colour_ledger]
  | zEq =>
    have h := PMCosmology.Composition.z_eq_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | hubbleAge =>
    norm_num [bounds, value, PMCosmology.Observer.hubbleAge_eq]
  | deceleration =>
    norm_num [bounds, value, PMCosmology.Observer.deceleration_eq]
  | darkRaw =>
    norm_num [bounds, value, PMCosmology.Composition.darkRatio]
  | pionPlusMeV =>
    have h := HadronConstants.Values.pionPlus_mev_value
    norm_num [bounds, value, HadronConstants.Values.pionPlus,
      HadronConstants.CompositeMasses.me, E8Substrate.Values.electronMassMeV] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | fPiMeV =>
    have h := HadronTransitions.Values.pionDecayConstantMeV_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | fKMeV =>
    have h := HadronTransitions.Values.kaonDecayConstantMeV_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | wRatio =>
    have h := E8Constants.Values.ratio_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | tauRatio =>
    have h := ParticleConstants.Values.tau_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | topRatio =>
    have h := ParticleConstants.Values.top_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | bOverS =>
    have h := ParticleConstants.Values.bOverS_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | cOverS =>
    have h := ParticleConstants.Values.cOverS_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauMuOverE =>
    have h := ParticleTransitions.Values.muOverECorrected_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauUniversality =>
    have h := ParticleTransitions.Values.universality_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauBeUndressed =>
    have h := HadronTransitions.TauHadronic.be_undressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauBeDressed =>
    have h := HadronTransitions.TauHadronic.be_dressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | rTauUndressed =>
    have h := HadronTransitions.TauHadronic.RtauUndressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | rTauDressed =>
    have h := HadronTransitions.TauHadronic.RtauDressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauLifetimeUndressed =>
    have h := HadronTransitions.TauHadronic.tauLifetime_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1.1, h.1.2]
  | tauLifetimeDressed =>
    have h := HadronTransitions.TauHadronic.tauLifetime_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.2.1, h.2.2]
  | bOverC =>
    have h := ParticleConstants.Values.bOverC_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | protonRadius =>
    have h := HadronConstants.Values.protonRadius_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | pion0MeV =>
    have h := HadronConstants.Values.pion0_mev_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | lambda0MeV =>
    have h := HadronConstants.Values.lambda0_template_mev
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | gANucleon =>
    have h := HadronTransitions.Values.gA_bounds
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | lambdaMomentCore =>
    have h := HadronConstants.Values.lambdaCore_bounds
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | omegaMomentCore =>
    have h := HadronConstants.Values.omegaCore_bounds
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | kaon0MeV =>
    have h := HadronConstants.Values.kaon0_mev_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | kaonPlusMeV =>
    have h := HadronConstants.Values.kaonPlus_mev_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | baryonPmJ =>
    have h := PMCosmology.Primordial.baryon_windows
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.1.le⟩
  | baryonPm3J =>
    have h := PMCosmology.Primordial.baryon_windows
    norm_num [bounds, value] at h ⊢
    exact ⟨h.2.2.1.le, h.2.2.2.le⟩
  | pmnsE33 =>
    have h := ParticleTransfer.Values.pmnsEntry_bounds 2 2
    norm_num [bounds, value, ParticleTransfer.PMNSIntervals.lower, ParticleTransfer.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | alphaG =>
    have h := E8Constants.Values.channels_as_frame
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | overhead | footprint | weakFraction | scalar | scalarToll | electronMassInput =>
    norm_num [bounds, value, E8Constants.Values.weakFraction, E8Constants.Values.scalar,
      overhead, footprint, clockRatio, selfCoupling, scalarStiffnessCost, E8Constants.Values.electronGeV_eq, E8Substrate.Values.electronMassGeV]

theorem keys_complete (k : Key) : k ∈ keys := by cases k <;> simp [keys]
set_option maxRecDepth 8000 in
theorem keys_unique : keys.Nodup := by decide

/-- Exact outward rounding of arbitrary rational endpoints, including negatives. -/
theorem rounded_lower (q : Rat) (digits : Nat) :
    (lowerScaled q digits : Rat) / scale digits ≤ q := by
  have hs : (0 : Rat) < scale digits := by unfold scale; positivity
  apply (div_le_iff₀ hs).mpr
  exact Rat.floor_le (q * scale digits)

theorem rounded_upper (q : Rat) (digits : Nat) :
    q ≤ (upperScaled q digits : Rat) / scale digits := by
  have hs : (0 : Rat) < scale digits := by unfold scale; positivity
  apply (le_div_iff₀ hs).mpr
  exact Rat.le_ceil

/-- The exact fractions represented by the printed decimal bounds enclose the
model value for every requested precision; extra digits do not tighten the catalogue. -/
theorem rounded_catalog_sound (k : Key) (digits : Nat) :
    (((lowerScaled (bounds k).1 digits : Rat) / scale digits : Rat) : ℝ) ≤ value k ∧
      value k ≤ (((upperScaled (bounds k).2 digits : Rat) / scale digits : Rat) : ℝ) := by
  have hl : (((lowerScaled (bounds k).1 digits : Rat) / scale digits : Rat) : ℝ) ≤
      ((bounds k).1 : ℝ) := by exact_mod_cast rounded_lower (bounds k).1 digits
  have hu : ((bounds k).2 : ℝ) ≤
      (((upperScaled (bounds k).2 digits : Rat) / scale digits : Rat) : ℝ) := by
    exact_mod_cast rounded_upper (bounds k).2 digits
  exact ⟨hl.trans (catalog_sound k).1, (catalog_sound k).2.trans hu⟩


/-! ## Lean formulas

`Key.leanFormula` (Catalog) must equal the Lean definition behind `value k`, printed by Lean:
the branch of `value`, followed through aliases (a definition whose body is another named
definition) to the first body that is arithmetic, then pretty-printed on one line. A stale or empty
line fails the build; the error lists the replacement lines. -/

open Lean Meta Elab Command

/-- Heads that end the alias walk: the body is a formula, not another name. -/
def formulaHeads : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Neg.neg, ``Inv.inv,
   ``Real.sqrt, ``Real.log, ``Real.exp, ``OfNat.ofNat, ``OfScientific.ofScientific,
   ``Nat.cast, ``Int.cast, ``Rat.cast, ``ite, ``dite]

/-- Namespaces whose definitions the walk may open. -/
def ownRoots : List Name :=
  [`E8Substrate, `E8Constants, `ParticleTransfer, `HadronSubstrate, `HadronAction, `HadronConstants, `HadronTransitions, `ParticleAction,
   `ParticleTransitions, `ParticleConstants, `PMCosmology, `PMAtoms, `E8Action,
   `ParticleSubstrate, `PersistenceMechanics, `E8Transitions, `E8Transfer, `E8PConstants]

/-- Compiler-generated matcher names (`foo.match_1`). -/
def isMatcherName (n : Name) : Bool := (n.toString.splitOn "match_").length > 1

/-- Follow aliases to the first arithmetic body. -/
partial def formulaBody (e : Expr) (fuel : Nat := 12) : MetaM Expr := do
  let e := e.headBeta
  let f := e.getAppFn
  if fuel = 0 || !f.isConst || formulaHeads.contains f.constName! then return e
  -- only the project's own definitions are opened; library constants (Matrix.vecCons,
  -- DFunLike.coe, Multiset.sum, ...) stay as written
  unless ownRoots.contains f.constName!.getRoot do return e
  if isMatcherName f.constName! then return e
  match ← unfoldDefinition? e with
  | some e' =>
    let e' := e'.headBeta
    if (e'.getAppFn.constName?.map isMatcherName).getD false then return e
    formulaBody e' (fuel - 1)
  | none => return e

/-- Follow the selected branch of the real-valued recipe through project definitions.
Do not count proof references or experimental comparison machinery as ingredients. -/
partial def recipeDeps (env : Environment) (e : Expr) (seen : NameSet := {}) : NameSet := Id.run do
  let mut out := seen
  for n in e.getUsedConstants do
    if ownRoots.contains n.getRoot && !out.contains n then
      out := out.insert n
      if let some (.defnInfo d) := env.find? n then
        out := recipeDeps env d.value out
  return out

/-- Require a disclosure wherever these named calculations occur, including indirect uses. -/
def checkedInputs : List (Name × String) :=
  [(`ParticleTransitions.DaughterCorrection.shift, "Nir (12)"),
   (`ParticleTransitions.MuonDecay.twoLoop, "H₂="),
   (`ParticleTransitions.MuonDecay.muonLoopThreeLoop, "μ₃="),
   (`HadronConstants.StrongDressing.fopt2, "FOPT"),
   (`HadronTransitions.TauHadronic.alphaStrongMid, "αₛ(mτ)="),
   (`HadronTransitions.KaonWidth.kaonDecayConstantE8, "kaon count="),
   (`HadronTransitions.PionCloud.cloudKeeps, "cloud="),
   (`HadronTransitions.NeutronContinuum.neutronRadiativeIntegral, "Iβ="),
   (`HadronTransitions.ChargedCurrentRate.deltaPi, "δπ="),
   (`HadronTransitions.ChargedCurrentRate.deltaK, "δK=")]

def checkInputs (c : Name) (e : Expr) : MetaM Unit := do
  let idExpr ← whnf (mkApp (mkConst ``E8PConstants.Key.id) (mkConst c))
  let .lit (.strVal id) := idExpr | throwError "missing literal id for {c}"
  let some k := E8PConstants.keys.find? (fun k => k.id == id) | throwError "unlisted {c}"
  let deps := recipeDeps (← getEnv) e
  let notes := String.intercalate " " k.inputDetails
  for (n, tag) in checkedInputs do
    if deps.contains n != notes.contains tag then
      throwError "{c}: dependency {n} used={deps.contains n}, check disclosure {tag}"

/-- The printed Lean formula for one key constructor. -/
def leanFormulaOf (c : Name) : MetaM String := do
  let e := mkApp (mkConst ``E8PConstants.ConstantReport.value) (mkConst c)
  let some e ← unfoldDefinition? e | throwError "cannot unfold value for {c}"
  let e ← whnfCore e
  checkInputs c e
  let body ← formulaBody e
  let fmt ← ppExpr body
  let str := (toString fmt).replace "\n" " "
  return " ".intercalate ((str.splitOn " ").filter (· ≠ ""))

elab "#check_lean_formulas" : command => liftTermElabM do
  let ctors := (← getConstInfoInduct ``E8PConstants.Key).ctors
  let mut bad : Array String := #[]
  for c in ctors do
    let want ← leanFormulaOf c
    let cur ← whnf (mkApp (mkConst ``E8PConstants.Key.leanFormula) (mkConst c))
    let have_ := match cur with | .lit (.strVal s) => s | _ => "<not a literal>"
    if want ≠ have_ then
      bad := bad.push s!"  | .{c.getString!} => {want.quote}"
  unless bad.isEmpty do
    throwError m!"Key.leanFormula is out of date for {bad.size} keys. Replace these lines in \
      tools/e8p/E8PConstants/Catalog.lean:\n{"\n".intercalate bad.toList}"

set_option maxHeartbeats 4000000 in
#check_lean_formulas

end E8PConstants.ConstantReport
