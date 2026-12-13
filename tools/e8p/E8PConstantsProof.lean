import E8Constants.Values
import HadronsSubstrate.Values
import HadronsTransitions.Values
import E8Substrate.Values
import PMFlavor.Values
import PMCosmology.Scaling
import PMCosmology.SubstrateLoad
import PMCosmology.Tensions
import PMCosmology.Primordial
import E8PConstants.HadronsSubstrate.CompositeMassPulls
import E8PConstants.ParticleAction.LeptonMassPulls
import E8PConstants.E8Constants.WeakMassPulls
import E8PConstants.E8Constants.ReadoutPulls
import E8PConstants.E8Constants.FermionLawPulls
import E8PConstants.E8Constants.StrongLedgerPulls
import E8PConstants.E8Constants.VevFormPulls
import HadronsSubstrate.MesonMasses
import HadronsTransitions.PionWidth
import HadronsTransitions.KaonWidth
import HadronsTransitions.KaonPionRatio
import ParticleAction.Values
import ParticleConstants.Values
import ParticleTransitions.Values
import PMCosmology.Background
import E8PConstants.E8Substrate.ExperimentalComparison
import E8PConstants.PMFlavor.ExperimentalPulls
import E8PConstants.E8Constants.ScalarAccounting
import E8PConstants.PMFlavor.FlavorPulls
import E8PConstants.HadronsSubstrate.CompositeMassPulls
import E8PConstants.E8Constants.HyperScope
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
  | .jarlskog => PMFlavor.Values.jarlskog
  | .load => PMCosmology.loadFactor
  | .hubbleLate => (674 : ℝ) / 10 * PMCosmology.loadFactor
  | .clusteringLate => (832 : ℝ) / 1000 / PMCosmology.loadFactor
  | .protonRatio => HadronsSubstrate.Values.proton
  | .neutronRatio => HadronsSubstrate.Values.neutron
  | .muonRatio => ParticleConstants.Values.muon
  | .hubbleSigma => (1 / 2 : ℝ) * PMCosmology.loadFactor
  | .s8Sigma => ((13 : ℝ) / 1000) / PMCosmology.loadFactor
  | .omegaRatio => PMCosmology.Tensions.omegaRatio
  | .wolfLambda => PMFlavor.Values.wolfLambda
  | .wolfA => PMFlavor.Values.wolfA
  | .wolfRho => PMFlavor.Values.wolfRho
  | .wolfEta => PMFlavor.Values.wolfEta
  | .sin2Theta12 => PMFlavor.Values.pmnsSin2 0
  | .sin2Theta23 => PMFlavor.Values.pmnsSin2 1
  | .sin2Theta13 => PMFlavor.Values.pmnsSin2 2
  | .pmnsJ => PMFlavor.Values.pmnsJarlskog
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
  | .pm3J => PMFlavor.Values.jarlskogGeo
  | .msOverMd => ParticleConstants.Values.sOverD
  | .msOverMud => ParticleConstants.Values.sOverMud
  | .muOverMd => ParticleConstants.Values.uOverD
  | .cabibbo => PMFlavor.Values.cabibbo
  | .nc => ((E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi : ℕ) : ℝ)
  | .weinbergGut => ((E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi : ℕ) : ℝ) / (2 * (E8Substrate.E8Values.D : ℝ))
  | .alphaG => E8Constants.Values.gravity E8Constants.Values.alpha
  | .boundaryStorage => (E8Substrate.E8Values.chi : ℝ) / ((E8Substrate.E8Values.sigma : ℝ) - E8Substrate.E8Values.chi)
  | .beta0 => E8Constants.beta0 3
  | .pmnsE11 => PMFlavor.Values.pmnsEntry 0 0
  | .pmnsE12 => PMFlavor.Values.pmnsEntry 0 1
  | .pmnsE13 => PMFlavor.Values.pmnsEntry 0 2
  | .pmnsE21 => PMFlavor.Values.pmnsEntry 1 0
  | .pmnsE22 => PMFlavor.Values.pmnsEntry 1 1
  | .pmnsE23 => PMFlavor.Values.pmnsEntry 1 2
  | .pmnsE31 => PMFlavor.Values.pmnsEntry 2 0
  | .pmnsE32 => PMFlavor.Values.pmnsEntry 2 1
  | .pmnsE33 => PMFlavor.Values.pmnsEntry 2 2
  | .tauRatio => ParticleConstants.Values.tau
  | .topRatio => ParticleConstants.Values.top
  | .bOverS => ParticleConstants.Values.bOverS
  | .cOverS => ParticleConstants.Values.cOverS
  | .bOverC => ParticleConstants.Values.bOverC
  | .tauMuOverE => ParticleTransitions.Values.muOverECorrected
  | .tauUniversality => ParticleTransitions.Values.universality
  | .tauBeUndressed => HadronsTransitions.TauHadronic.BeUndressed
  | .tauBeDressed => HadronsTransitions.TauHadronic.BeDressed
  | .rTauUndressed => HadronsTransitions.TauHadronic.RtauUndressed
  | .rTauDressed => HadronsTransitions.TauHadronic.RtauDressed
  | .tauLifetimeUndressed => HadronsTransitions.TauHadronic.tauLifetimeUndressedSeconds
  | .tauLifetimeDressed => HadronsTransitions.TauHadronic.tauLifetimeDressedSeconds
  | .protonRadius => 4 * HadronsSubstrate.CompositeMasses.hbarc / (HadronsSubstrate.Values.proton * HadronsSubstrate.CompositeMasses.me)
  | .pion0MeV => HadronsSubstrate.Values.pion0 * HadronsSubstrate.CompositeMasses.me
  | .kaon0MeV => HadronsSubstrate.Values.kaon0 * HadronsSubstrate.CompositeMasses.me
  | .kaonPlusMeV => HadronsSubstrate.Values.kaonPlus * HadronsSubstrate.CompositeMasses.me
  | .baryonPmJ => PMCosmology.Primordial.baryonRatio PMFlavor.Values.jarlskog
  | .baryonPm3J => PMCosmology.Primordial.baryonRatio PMFlavor.Values.jarlskogGeo
  | .pionPlusMeV => HadronsSubstrate.Values.pionPlus * HadronsSubstrate.CompositeMasses.me
  | .lambda0MeV => HadronsSubstrate.HadronForm.template HadronsSubstrate.Composite.lambda0 * HadronsSubstrate.CompositeMasses.me
  | .gANucleon => HadronsTransitions.Values.gA
  | .lambdaMomentCore => HadronsSubstrate.Values.lambdaCore
  | .omegaMomentCore => HadronsSubstrate.Values.omegaCore
  | .fPiMeV => HadronsTransitions.Values.pionDecayConstantE8 * HadronsSubstrate.CompositeMasses.me
  | .fKMeV => HadronsTransitions.Values.kaonDecayConstantE8 * HadronsSubstrate.CompositeMasses.me
  | .wRatio => Real.sqrt (1 - E8Constants.clockRatio)
  | .gaugeHyper => E8Constants.Values.ledger E8Constants.Values.reqY
  | .gaugeColour => E8Constants.Values.colourLedger
  | .zEq => 1075 * Real.pi
  | .darkRaw => PMCosmology.darkRatio
  | .cLight => E8Substrate.speedOfLight
  | .vonKlitzing => E8Substrate.vonKlitzing
  | .planckChargeAtt => E8Substrate.planckChargeAttenuation
  | .planckChargeRatio => E8Substrate.planckChargeRatio
  | .planckMass => E8Constants.Values.planckMass
  | .ckmS13 => PMFlavor.Values.ckmS13
  | .ckmS23 => PMFlavor.Values.ckmS23
  | .ckmVcb => PMFlavor.Values.vcb
  | .wMassUnc => Real.sqrt (E8Constants.Values.wMassSquared E8Constants.Values.alpha E8Constants.Values.electronGeV)
  | .zMassUnc => Real.sqrt (E8Constants.Values.zMassSquared E8Constants.Values.alpha E8Constants.Values.electronGeV)
  | .gWeak => Real.sqrt E8Constants.Values.weakSquared
  | .gPrime => Real.sqrt E8Constants.Values.hyperchargeSquared
  | .electronClosure => E8Constants.Values.electronClosureRatio
  | .vud => PMFlavor.Values.vud
  | .vudDressed => PMFlavor.Values.vudDressed
  | .neutronSpectralFraction => HadronsTransitions.neutronSpectralFraction
  | .muonLifetimeSeconds => ParticleTransitions.Values.muonLifetimeSeconds
  | .neutronLifetimePredicted => HadronsTransitions.Values.neutronLifetimeContinuumCoulombSeconds
  | .pionLifetimePredicted => HadronsTransitions.Values.pionMuLifetimeSeconds
  | .kaonMuLifetimeSeconds => HadronsTransitions.Values.kaonMuLifetimeSeconds
  | .kaonPionRatio => HadronsTransitions.Values.kaonPionRatioRadiative
  | .pionFiniteWidth => HadronsTransitions.pionFiniteWidth
  | .pionFiniteLifetime => HadronsTransitions.pionFiniteLifetime
  | .kaonFiniteWidth => HadronsTransitions.kaonFiniteWidth
  | .kaonFiniteLifetime => HadronsTransitions.kaonFiniteLifetime
  | .neutralPionFiniteWidth => HadronsTransitions.neutralPionFiniteWidth
  | .neutralPionFiniteLifetime => HadronsTransitions.neutralPionFiniteLifetime
  | .pionFiniteLifetimeSeconds => HadronsTransitions.pionFiniteLifetimeSeconds
  | .kaonFiniteLifetimeSeconds => HadronsTransitions.kaonFiniteLifetimeSeconds
  | .neutralPionFiniteLifetimeSeconds => HadronsTransitions.Values.neutralPionFiniteLifetimeSeconds
  | .bRes => E8Constants.residual E8Constants.Values.alpha
  | .rydbergEV => PMAtoms.rydbergEV
  | .bohrRadius => PMAtoms.bohrRadiusAngstrom
  | .shell4 => PMAtoms.shellCapacity 4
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
    have h := PMFlavor.Values.jarlskog_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | protonRatio =>
    have h := HadronsSubstrate.Values.proton_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | neutronRatio =>
    have h := HadronsSubstrate.Values.neutron_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | muonRatio =>
    have h := ParticleConstants.Values.muon_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | omegaRatio =>
    have h := PMCosmology.Tensions.omegaRatio_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfLambda =>
    have h := PMFlavor.Values.wolfLambda_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfA =>
    have h := PMFlavor.Values.wolfA_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfRho =>
    have h := PMFlavor.Values.wolfRho_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | wolfEta =>
    have h := PMFlavor.Values.wolfEta_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | sin2Theta12 =>
    have h := PMFlavor.Values.pmnsSin2_bounds (0 : Fin 3)
    have h1 : (0.314159 : ℝ) < PMFlavor.Values.pmnsSin2 (0 : Fin 3) := by simpa using h.1
    have h2 : PMFlavor.Values.pmnsSin2 (0 : Fin 3) < (0.314160 : ℝ) := by simpa using h.2
    norm_num [bounds, value]
    exact ⟨by linarith, by linarith⟩
  | sin2Theta23 =>
    have h := PMFlavor.Values.pmnsSin2_bounds (1 : Fin 3)
    have h1 : (0.57479 : ℝ) < PMFlavor.Values.pmnsSin2 (1 : Fin 3) := by simpa using h.1
    have h2 : PMFlavor.Values.pmnsSin2 (1 : Fin 3) < (0.57481 : ℝ) := by simpa using h.2
    norm_num [bounds, value]
    exact ⟨by linarith, by linarith⟩
  | sin2Theta13 =>
    have h := PMFlavor.Values.pmnsSin2_bounds (2 : Fin 3)
    have h1 : (0.0218920 : ℝ) < PMFlavor.Values.pmnsSin2 (2 : Fin 3) := by simpa using h.1
    have h2 : PMFlavor.Values.pmnsSin2 (2 : Fin 3) < (0.0218921 : ℝ) := by simpa using h.2
    norm_num [bounds, value]
    exact ⟨by linarith, by linarith⟩
  | pmnsJ =>
    have h := PMFlavor.Values.pmnsJarlskog_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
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
    have h := PMFlavor.Values.jarlskogGeo_bounds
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
    have h := PMFlavor.Values.cabibbo_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | beta0 => norm_num [bounds, value, E8Constants.beta0]
  | pmnsE11 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 0 0
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE12 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 0 1
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE13 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 0 2
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE21 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 1 0
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE22 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 1 1
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE23 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 1 2
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE31 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 2 0
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pmnsE32 =>
    have h := PMFlavor.Values.pmnsEntry_bounds 2 1
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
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
    have h := PMAtoms.shell_capacities
    norm_num [bounds, value] at h ⊢
    exact ⟨h.2.2.2.le, h.2.2.2.le⟩
  | generations => norm_num [bounds, value, E8Substrate.Generation.card]
  | vud =>
    have h := PMFlavor.Values.vud_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | vudDressed =>
    have h := PMFlavor.Values.vudDressed_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronSpectralFraction =>
    have h := HadronsTransitions.neutronSpectralFraction_bounds_weighted
    norm_num [bounds, value] at h ⊢
    exact h
  | muonLifetimeSeconds =>
    have h := ParticleTransitions.Values.muonLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronLifetimePredicted =>
    have h := HadronsTransitions.Values.neutronLifetimeContinuumCoulombSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionLifetimePredicted =>
    have h := HadronsTransitions.Values.pionMuLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonMuLifetimeSeconds =>
    have h := HadronsTransitions.Values.kaonMuLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonPionRatio =>
    have h := HadronsTransitions.Values.kaonPionRatioRadiative_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteWidth =>
    have h := HadronsTransitions.pionFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteLifetime =>
    have h := HadronsTransitions.pionFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteWidth =>
    have h := HadronsTransitions.kaonFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteLifetime =>
    have h := HadronsTransitions.kaonFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteWidth =>
    have h := HadronsTransitions.neutralPionFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteLifetime =>
    have h := HadronsTransitions.neutralPionFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteLifetimeSeconds =>
    have h := HadronsTransitions.pionFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteLifetimeSeconds =>
    have h := HadronsTransitions.kaonFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteLifetimeSeconds =>
    have h := HadronsTransitions.Values.neutralPionFiniteLifetimeSeconds_bounds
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
    have h := PMFlavor.Values.ckmS13_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | ckmS23 =>
    have h := PMFlavor.Values.ckmS23_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | ckmVcb =>
    have h := PMFlavor.Values.vcb_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | gaugeHyper =>
    have h : E8Constants.Values.ledger E8Constants.Values.reqY = 6446/43 := by
      rw [E8Constants.Values.hyper_value]; norm_num [E8Constants.overhead]
    simp only [value]; rw [h]; norm_num [bounds]
  | gaugeColour =>
    simp [bounds, value, E8Constants.Values.colour_ledger]
  | zEq =>
    have h := PMCosmology.Background.z_eq_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | darkRaw =>
    norm_num [bounds, value, PMCosmology.darkRatio]
  | pionPlusMeV =>
    have h := HadronsSubstrate.Values.pionPlus_mev_value
    norm_num [bounds, value, HadronsSubstrate.Values.pionPlus,
      HadronsSubstrate.CompositeMasses.me, E8Substrate.Values.electronMassMeV] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | fPiMeV =>
    have h := HadronsTransitions.Values.pionDecayConstantMeV_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | fKMeV =>
    have h := HadronsTransitions.Values.kaonDecayConstantMeV_bounds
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
    have h := HadronsTransitions.TauHadronic.be_undressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauBeDressed =>
    have h := HadronsTransitions.TauHadronic.be_dressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | rTauUndressed =>
    have h := HadronsTransitions.TauHadronic.RtauUndressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | rTauDressed =>
    have h := HadronsTransitions.TauHadronic.RtauDressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauLifetimeUndressed =>
    have h := HadronsTransitions.TauHadronic.tauLifetime_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1.1, h.1.2]
  | tauLifetimeDressed =>
    have h := HadronsTransitions.TauHadronic.tauLifetime_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.2.1, h.2.2]
  | bOverC =>
    have h := ParticleConstants.Values.bOverC_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | protonRadius =>
    have h := HadronsSubstrate.Values.protonRadius_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | pion0MeV =>
    have h := HadronsSubstrate.Values.pion0_mev_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | lambda0MeV =>
    have h := HadronsSubstrate.Values.lambda0_template_mev
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | gANucleon =>
    have h := HadronsTransitions.Values.gA_bounds
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | lambdaMomentCore =>
    have h := HadronsSubstrate.Values.lambdaCore_bounds
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | omegaMomentCore =>
    have h := HadronsSubstrate.Values.omegaCore_bounds
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | kaon0MeV =>
    have h := HadronsSubstrate.Values.kaon0_mev_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | kaonPlusMeV =>
    have h := HadronsSubstrate.Values.kaonPlus_mev_value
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
    have h := PMFlavor.Values.pmnsEntry_bounds 2 2
    norm_num [bounds, value, PMFlavor.PMNSIntervals.lower, PMFlavor.PMNSIntervals.upper] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | alphaG =>
    have h := E8Constants.Values.channels_as_frame
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | hubbleSigma => norm_num [bounds, value, PMCosmology.loadFactor]
  | s8Sigma => norm_num [bounds, value, PMCosmology.loadFactor]
  | load => norm_num [bounds, value, PMCosmology.loadFactor]
  | hubbleLate => norm_num [bounds, value, PMCosmology.loadFactor]
  | clusteringLate => norm_num [bounds, value, PMCosmology.loadFactor]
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
  [`E8Substrate, `E8Constants, `PMFlavor, `HadronsSubstrate, `HadronsTransitions, `ParticleAction,
   `ParticleTransitions, `ParticleConstants, `PMCosmology, `PMAtoms, `E8Action,
   `ParticleSubstrate, `PersistenceMechanics, `E8PConstants]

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

/-- The printed Lean formula for one key constructor. -/
def leanFormulaOf (c : Name) : MetaM String := do
  let e := mkApp (mkConst ``E8PConstants.ConstantReport.value) (mkConst c)
  let some e ← unfoldDefinition? e | throwError "cannot unfold value for {c}"
  let e ← whnfCore e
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

#check_lean_formulas

end E8PConstants.ConstantReport
