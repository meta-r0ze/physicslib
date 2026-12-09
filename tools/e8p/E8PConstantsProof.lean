import PMConstants.Values
import PMHadrons.Values
import PMHadronsDecay.Values
import PMSubstrate.Impedance
import PMFlavor.Values
import PMCosmology.Scaling
import PMCosmology.SubstrateLoad
import PMCosmology.Tensions
import PMCosmology.Primordial
import E8PConstants.PMHadrons.CompositeMassPulls
import E8PConstants.PMElementaryParticles.LeptonMassPulls
import E8PConstants.PMConstants.WeakMassPulls
import E8PConstants.PMConstants.ReadoutPulls
import E8PConstants.PMConstants.FermionLawPulls
import E8PConstants.PMConstants.StrongLedgerPulls
import E8PConstants.PMConstants.VevFormPulls
import PMHadrons.MesonMasses
import PMHadronsDecay.PionWidth
import PMHadronsDecay.KaonWidth
import PMHadronsDecay.KaonPionRatio
import PMHadronsDecay.DecayInstantiation
import PMElementaryParticles.Values
import PMFermionConstants.Values
import PMElementaryParticlesDecay.Values
import PMCosmology.Background
import PMSubstrate.Readouts
import E8PConstants.PMSubstrate.ExperimentalComparison
import E8PConstants.PMAtoms.E8TickUnit
import E8PConstants.PMFlavor.ExperimentalPulls
import E8PConstants.PMConstants.ScalarAccounting
import E8PConstants.PMFlavor.FlavourPulls
import E8PConstants.PMHadrons.CompositeMassPulls
import E8PConstants.PMConstants.HyperScope
import PMAtoms
import E8PConstants

/-! Build-time certificates for the executable's exact shared catalog.
This module is a required build dependency of `pm-constants`, but is not
linked into its lightweight runtime. No Real definition is evaluated there. -/
noncomputable section
namespace PMConstants.ConstantReport
open E8PConstants

def value : Key → ℝ
  | .inverseAlpha => PMSubstrate.geometricIndex
  | .alpha => PMConstants.Values.alpha
  | .overhead => overhead
  | .footprint => footprint
  | .weakFraction => PMConstants.Values.weakFraction
  | .scalar => PMConstants.Values.scalar
  | .scalarToll => scalarStiffnessCost
  | .electronYukawa => PMConstants.Values.electronYukawa
  | .strong => PMConstants.Values.strong
  | .vevRatio => PMConstants.Values.vevRatio PMConstants.Values.alpha
  | .electronMassInput => PMConstants.Values.electronGeV
  | .vev => PMConstants.Values.vev PMConstants.Values.electronGeV
  | .higgsMass => PMConstants.Values.higgsMass PMConstants.Values.electronGeV
  | .fermi => PMConstants.Values.fermi PMConstants.Values.electronGeV
  | .jarlskog => PMFlavor.Values.jarlskog
  | .load => PMCosmology.loadFactor
  | .hubbleLate => (674 : ℝ) / 10 * PMCosmology.loadFactor
  | .clusteringLate => (832 : ℝ) / 1000 / PMCosmology.loadFactor
  | .protonRatio => PMHadrons.Values.proton
  | .neutronRatio => PMHadrons.Values.neutron
  | .muonRatio => PMFermionConstants.Values.muon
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
  | .delta => (PMSubstrate.baseline.period : ℝ)
  | .nu => (PMSubstrate.baseline.sectorChannels : ℝ)
  | .sigma => (PMSubstrate.baseline.embeddingDimension : ℝ)
  | .chi => (PMSubstrate.baseline.eulerCharacteristic : ℝ)
  | .dimD => (PMSubstrate.baseline.dimension : ℝ)
  | .cap => PMSubstrate.capacityTerm PMSubstrate.baseline
  | .mapT => PMSubstrate.mapTerm PMSubstrate.baseline
  | .protocol => PMSubstrate.protocolTerm PMSubstrate.baseline
  | .governor => PMSubstrate.governorTerm PMSubstrate.baseline
  | .toll => PMSubstrate.tollTerm PMSubstrate.baseline
  | .margin => PMSubstrate.marginTerm PMSubstrate.baseline
  | .lIntrinsic => (PMSubstrate.baseline.intrinsicLoad : ℝ)
  | .lEmbed => (PMSubstrate.baseline.embeddingLoad : ℝ)
  | .lSubstrate => (PMSubstrate.baseline.substrateLoad : ℝ)
  | .nSites => (PMSubstrate.baseline.nodeCapacity : ℝ)
  | .rm => (PMSubstrate.baseline.resolution : ℝ)
  | .pm3J => PMFlavor.Values.jarlskogGeo
  | .msOverMd => PMFermionConstants.Values.sOverD
  | .msOverMud => PMFermionConstants.Values.sOverMud
  | .muOverMd => PMFermionConstants.Values.uOverD
  | .cabibbo => PMFlavor.Values.cabibbo
  | .nc => ((PMSubstrate.baseline.embeddingDimension - PMSubstrate.baseline.eulerCharacteristic : ℕ) : ℝ)
  | .weinbergGut => ((PMSubstrate.baseline.embeddingDimension - PMSubstrate.baseline.eulerCharacteristic : ℕ) : ℝ) / (2 * (PMSubstrate.baseline.dimension : ℝ))
  | .alphaG => PMConstants.Values.gravity PMConstants.Values.alpha
  | .boundaryStorage => (PMSubstrate.baseline.eulerCharacteristic : ℝ) / ((PMSubstrate.baseline.embeddingDimension : ℝ) - PMSubstrate.baseline.eulerCharacteristic)
  | .beta0 => PMConstants.beta0 3
  | .pmnsE11 => PMFlavor.Values.pmnsEntry 0 0
  | .pmnsE12 => PMFlavor.Values.pmnsEntry 0 1
  | .pmnsE13 => PMFlavor.Values.pmnsEntry 0 2
  | .pmnsE21 => PMFlavor.Values.pmnsEntry 1 0
  | .pmnsE22 => PMFlavor.Values.pmnsEntry 1 1
  | .pmnsE23 => PMFlavor.Values.pmnsEntry 1 2
  | .pmnsE31 => PMFlavor.Values.pmnsEntry 2 0
  | .pmnsE32 => PMFlavor.Values.pmnsEntry 2 1
  | .pmnsE33 => PMFlavor.Values.pmnsEntry 2 2
  | .tauRatio => PMFermionConstants.Values.tau
  | .topRatio => PMFermionConstants.Values.top
  | .bOverS => PMFermionConstants.Values.bOverS
  | .cOverS => PMFermionConstants.Values.cOverS
  | .bOverC => PMFermionConstants.Values.bOverC
  | .tauMuOverE => PMElementaryParticlesDecay.Values.muOverECorrected
  | .tauUniversality => PMElementaryParticlesDecay.Values.universality
  | .tauBeUndressed => PMHadronsDecay.TauHadronic.BeUndressed
  | .tauBeDressed => PMHadronsDecay.TauHadronic.BeDressed
  | .rTauUndressed => PMHadronsDecay.TauHadronic.RtauUndressed
  | .rTauDressed => PMHadronsDecay.TauHadronic.RtauDressed
  | .tauLifetimeUndressed => PMHadronsDecay.TauHadronic.tauLifetimeUndressedSeconds
  | .tauLifetimeDressed => PMHadronsDecay.TauHadronic.tauLifetimeDressedSeconds
  | .protonRadius => 4 * PMHadrons.CompositeMasses.hbarc / (PMHadrons.Values.proton * PMHadrons.CompositeMasses.me)
  | .pion0MeV => PMHadrons.Values.pion0 * PMHadrons.CompositeMasses.me
  | .kaon0MeV => PMHadrons.Values.kaon0 * PMHadrons.CompositeMasses.me
  | .kaonPlusMeV => PMHadrons.Values.kaonPlus * PMHadrons.CompositeMasses.me
  | .baryonPmJ => PMCosmology.Primordial.baryonRatio PMFlavor.Values.jarlskog
  | .baryonPm3J => PMCosmology.Primordial.baryonRatio PMFlavor.Values.jarlskogGeo
  | .pionPlusMeV => PMHadrons.Values.pionPlus * PMHadrons.CompositeMasses.me
  | .fPiMeV => PMHadronsDecay.Values.pionDecayConstantE8 * PMHadrons.CompositeMasses.me
  | .fKMeV => PMHadronsDecay.Values.kaonDecayConstantE8 * PMHadrons.CompositeMasses.me
  | .wRatio => Real.sqrt (1 - PMConstants.clockRatio)
  | .gaugeHyper => PMConstants.Values.ledger PMConstants.Values.reqY
  | .gaugeColour => PMConstants.Values.colourLedger
  | .zEq => 1075 * Real.pi
  | .darkRaw => PMCosmology.darkRatio
  | .cLight => PMSubstrate.speedOfLight
  | .vonKlitzing => PMSubstrate.vonKlitzing
  | .planckChargeAtt => PMSubstrate.planckChargeAttenuation
  | .planckChargeRatio => PMSubstrate.planckChargeRatio
  | .planckMass => PMConstants.Values.planckMass
  | .ckmS13 => PMFlavor.Values.ckmS13
  | .ckmS23 => PMFlavor.Values.ckmS23
  | .ckmVcb => PMFlavor.Values.vcb
  | .wMassUnc => Real.sqrt (PMConstants.Values.wMassSquared PMConstants.Values.alpha PMConstants.Values.electronGeV)
  | .zMassUnc => Real.sqrt (PMConstants.Values.zMassSquared PMConstants.Values.alpha PMConstants.Values.electronGeV)
  | .gWeak => Real.sqrt PMConstants.Values.weakSquared
  | .gPrime => Real.sqrt PMConstants.Values.hyperchargeSquared
  | .electronClosure => PMConstants.Values.electronClosureRatio
  | .vud => PMFlavor.Values.vud
  | .vudDressed => PMFlavor.Values.vudDressed
  | .neutronSpectralFraction => PMHadronsDecay.neutronSpectralFraction
  | .neutronLifetimeE8 => PMHadronsDecay.neutronLifetimeE8
  | .muonLifetimeSeconds => PMElementaryParticlesDecay.Values.muonLifetimeSeconds
  | .neutronLifetimeSeconds => PMHadronsDecay.neutronLifetimeSeconds
  | .neutronLifetimePredicted => PMHadronsDecay.Values.neutronLifetimeContinuumCoulombSeconds
  | .pionLifetimePredicted => PMHadronsDecay.Values.pionMuLifetimeSeconds
  | .kaonMuLifetimeSeconds => PMHadronsDecay.Values.kaonMuLifetimeSeconds
  | .kaonPionRatio => PMHadronsDecay.Values.kaonPionRatioRadiative
  | .neutronLifetimeUnified => PMHadronsDecay.Values.neutronLifetimeUnifiedSeconds
  | .pionFiniteWidth => PMHadronsDecay.pionFiniteWidth
  | .pionFiniteLifetime => PMHadronsDecay.pionFiniteLifetime
  | .kaonFiniteWidth => PMHadronsDecay.kaonFiniteWidth
  | .kaonFiniteLifetime => PMHadronsDecay.kaonFiniteLifetime
  | .neutralPionFiniteWidth => PMHadronsDecay.neutralPionFiniteWidth
  | .neutralPionFiniteLifetime => PMHadronsDecay.neutralPionFiniteLifetime
  | .pionFiniteLifetimeSeconds => PMHadronsDecay.pionFiniteLifetimeSeconds
  | .kaonFiniteLifetimeSeconds => PMHadronsDecay.kaonFiniteLifetimeSeconds
  | .neutralPionFiniteLifetimeSeconds => PMHadronsDecay.Values.neutralPionFiniteLifetimeSeconds
  | .bRes => PMConstants.residual PMConstants.Values.alpha
  | .rydbergEV => PMAtoms.rydbergEV
  | .bohrRadius => PMAtoms.bohrRadiusAngstrom
  | .shell4 => PMAtoms.shellCapacity 4
  | .generations => (Fintype.card PMSubstrate.Generation : ℝ)

/-- Every runtime row is certified against the named current model definition. -/
theorem catalog_sound (k : Key) : ((bounds k).1 : ℝ) ≤ value k ∧ value k ≤ ((bounds k).2 : ℝ) := by
  cases k with
  | inverseAlpha =>
    have h := PMSubstrate.geometricIndex_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | alpha =>
    have h := PMConstants.Values.alpha_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | electronYukawa =>
    have h := PMConstants.Values.electron_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | strong =>
    have h := PMConstants.Values.strong_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | vevRatio =>
    have h := PMConstants.Values.vev_ratio_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | vev =>
    have h := PMConstants.Values.vev_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | higgsMass =>
    have h := PMConstants.Values.higgs_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | fermi =>
    have h := PMConstants.Values.fermi_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | jarlskog =>
    have h := PMFlavor.Values.jarlskog_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | protonRatio =>
    have h := PMHadrons.Values.proton_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | neutronRatio =>
    have h := PMHadrons.Values.neutron_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | muonRatio =>
    have h := PMFermionConstants.Values.muon_value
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
  | delta => norm_num [bounds, value, PMSubstrate.baseline]
  | nu => norm_num [bounds, value, PMSubstrate.baseline]
  | sigma => norm_num [bounds, value, PMSubstrate.baseline]
  | chi => norm_num [bounds, value, PMSubstrate.baseline]
  | dimD => norm_num [bounds, value, PMSubstrate.baseline]
  | cap =>
    have h1 := Real.pi_gt_d20
    have h2 := Real.pi_lt_d20
    norm_num [bounds, value, PMSubstrate.capacityTerm, PMSubstrate.baseline] at ⊢
    constructor <;> nlinarith
  | mapT => norm_num [bounds, value, PMSubstrate.mapTerm, PMSubstrate.baseline]
  | protocol => norm_num [bounds, value, PMSubstrate.protocolTerm, PMSubstrate.baseline,
      PMSubstrate.Parameters.resolution]
  | governor => norm_num [bounds, value, PMSubstrate.governorTerm, PMSubstrate.baseline]
  | toll => norm_num [bounds, value, PMSubstrate.tollTerm, PMSubstrate.baseline,
      PMSubstrate.Parameters.nodeCapacity, PMSubstrate.Parameters.resolution]
  | margin => norm_num [bounds, value, PMSubstrate.marginTerm, PMSubstrate.baseline,
      PMSubstrate.Parameters.embeddingLoad, PMSubstrate.Parameters.intrinsicLoad]
  | lIntrinsic => norm_num [bounds, value, PMSubstrate.baseline, PMSubstrate.Parameters.intrinsicLoad]
  | lEmbed => norm_num [bounds, value, PMSubstrate.baseline, PMSubstrate.Parameters.embeddingLoad, PMSubstrate.Parameters.intrinsicLoad]
  | lSubstrate => norm_num [bounds, value, PMSubstrate.baseline, PMSubstrate.Parameters.substrateLoad, PMSubstrate.Parameters.resolution]
  | nSites => norm_num [bounds, value, PMSubstrate.baseline, PMSubstrate.Parameters.nodeCapacity]
  | rm => norm_num [bounds, value, PMSubstrate.baseline, PMSubstrate.Parameters.resolution]
  | nc => norm_num [bounds, value, PMSubstrate.baseline]
  | weinbergGut => norm_num [bounds, value, PMSubstrate.baseline]
  | boundaryStorage => norm_num [bounds, value, PMSubstrate.baseline]
  | pm3J =>
    have h := PMFlavor.Values.jarlskogGeo_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | msOverMd =>
    have h := PMFermionConstants.Values.sOverD_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | msOverMud =>
    have h := PMFermionConstants.Values.sOverMud_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | muOverMd =>
    have h := PMFermionConstants.Values.uOverD_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | cabibbo =>
    have h := PMFlavor.Values.cabibbo_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | beta0 => norm_num [bounds, value, PMConstants.beta0]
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
  | generations => norm_num [bounds, value, PMSubstrate.Generation.card]
  | vud =>
    have h := PMFlavor.Values.vud_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | vudDressed =>
    have h := PMFlavor.Values.vudDressed_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronSpectralFraction =>
    have h := PMHadronsDecay.neutronSpectralFraction_bounds_weighted
    norm_num [bounds, value] at h ⊢
    exact h
  | neutronLifetimeE8 =>
    have h := PMHadronsDecay.neutronLifetimeE8_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | muonLifetimeSeconds =>
    have h := PMElementaryParticlesDecay.Values.muonLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronLifetimeSeconds =>
    have h := PMHadronsDecay.neutronLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronLifetimePredicted =>
    have h := PMHadronsDecay.Values.neutronLifetimeContinuumCoulombSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionLifetimePredicted =>
    have h := PMHadronsDecay.Values.pionMuLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonMuLifetimeSeconds =>
    have h := PMHadronsDecay.Values.kaonMuLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonPionRatio =>
    have h := PMHadronsDecay.Values.kaonPionRatioRadiative_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutronLifetimeUnified =>
    have h := PMHadronsDecay.Values.neutronLifetimeUnifiedSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteWidth =>
    have h := PMHadronsDecay.pionFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteLifetime =>
    have h := PMHadronsDecay.pionFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteWidth =>
    have h := PMHadronsDecay.kaonFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteLifetime =>
    have h := PMHadronsDecay.kaonFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteWidth =>
    have h := PMHadronsDecay.neutralPionFiniteWidth_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteLifetime =>
    have h := PMHadronsDecay.neutralPionFiniteLifetime_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | pionFiniteLifetimeSeconds =>
    have h := PMHadronsDecay.pionFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | kaonFiniteLifetimeSeconds =>
    have h := PMHadronsDecay.kaonFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | neutralPionFiniteLifetimeSeconds =>
    have h := PMHadronsDecay.Values.neutralPionFiniteLifetimeSeconds_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | bRes =>
    have h := PMConstants.Values.residual_tight_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | wMassUnc =>
    have h := PMConstants.Values.w_mass_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | zMassUnc =>
    have h := PMConstants.Values.z_mass_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | gWeak =>
    have h := PMConstants.Values.coupling_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.1.le, h.1.2.le⟩
  | gPrime =>
    have h := PMConstants.Values.coupling_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.2.1.1.le, h.2.1.2.le⟩
  | electronClosure =>
    have h := PMConstants.Values.electron_closure_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | cLight => norm_num [bounds, value, PMSubstrate.speedOfLight]
  | vonKlitzing =>
    have h := PMSubstrate.vonKlitzing_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | planckChargeAtt =>
    have h := PMSubstrate.planckChargeAttenuation_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | planckChargeRatio =>
    have h := PMSubstrate.planckChargeRatio_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | planckMass =>
    have h := PMConstants.Values.planckMass_bounds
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
    have h : PMConstants.Values.ledger PMConstants.Values.reqY = 6446/43 := by
      rw [PMConstants.Values.hyper_value]; norm_num [PMConstants.overhead]
    simp only [value]; rw [h]; norm_num [bounds]
  | gaugeColour =>
    simp [bounds, value, PMConstants.Values.colour_ledger]
  | zEq =>
    have h := PMCosmology.Background.z_eq_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | darkRaw =>
    norm_num [bounds, value, PMCosmology.darkRatio]
  | pionPlusMeV =>
    have h := PMHadrons.Values.pionPlus_mev_value
    norm_num [bounds, value, PMHadrons.Values.pionPlus,
      PMHadrons.MesonMasses.pionCoulomb,
      PMHadrons.MesonMasses.pionTopological,
      PMHadrons.MesonMasses.pionLeak,
      PMHadrons.MesonMasses.pionSymmetry,
      PMHadrons.MesonMasses.pionAnchor,
      PMHadrons.MesonMasses.pionChargeLoad,
      PMHadrons.CompositeMasses.me, PMSubstrate.SIUnits.electronMassMeV] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | fPiMeV =>
    have h := PMHadronsDecay.Values.pionDecayConstantMeV_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | fKMeV =>
    have h := PMHadronsDecay.Values.kaonDecayConstantMeV_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | wRatio =>
    have h := PMConstants.Values.ratio_bounds
    norm_num [bounds, value] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | tauRatio =>
    have h := PMFermionConstants.Values.tau_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | topRatio =>
    have h := PMFermionConstants.Values.top_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | bOverS =>
    have h := PMFermionConstants.Values.bOverS_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | cOverS =>
    have h := PMFermionConstants.Values.cOverS_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauMuOverE =>
    have h := PMElementaryParticlesDecay.Values.muOverECorrected_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauUniversality =>
    have h := PMElementaryParticlesDecay.Values.universality_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauBeUndressed =>
    have h := PMHadronsDecay.TauHadronic.be_undressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauBeDressed =>
    have h := PMHadronsDecay.TauHadronic.be_dressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | rTauUndressed =>
    have h := PMHadronsDecay.TauHadronic.RtauUndressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | rTauDressed =>
    have h := PMHadronsDecay.TauHadronic.RtauDressed_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | tauLifetimeUndressed =>
    have h := PMHadronsDecay.TauHadronic.tauLifetime_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1.1, h.1.2]
  | tauLifetimeDressed =>
    have h := PMHadronsDecay.TauHadronic.tauLifetime_bounds
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.2.1, h.2.2]
  | bOverC =>
    have h := PMFermionConstants.Values.bOverC_value
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | protonRadius =>
    have h := PMHadrons.Values.protonRadius_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | pion0MeV =>
    have h := PMHadrons.Values.pion0_mev_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | kaon0MeV =>
    have h := PMHadrons.Values.kaon0_mev_value
    norm_num [bounds, value] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | kaonPlusMeV =>
    have h := PMHadrons.Values.kaonPlus_mev_value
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
    have h := PMConstants.Values.channels_as_frame
    norm_num [bounds, value] at ⊢
    constructor <;> linarith [h.1, h.2]
  | hubbleSigma => norm_num [bounds, value, PMCosmology.loadFactor]
  | s8Sigma => norm_num [bounds, value, PMCosmology.loadFactor]
  | load => norm_num [bounds, value, PMCosmology.loadFactor]
  | hubbleLate => norm_num [bounds, value, PMCosmology.loadFactor]
  | clusteringLate => norm_num [bounds, value, PMCosmology.loadFactor]
  | overhead | footprint | weakFraction | scalar | scalarToll | electronMassInput =>
    norm_num [bounds, value, PMConstants.Values.weakFraction, PMConstants.Values.scalar,
      overhead, footprint, clockRatio, selfCoupling, scalarStiffnessCost, PMConstants.Values.electronGeV_eq, PMSubstrate.SIUnits.electronMassGeV]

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
model value for every requested precision; extra digits do not tighten the catalog. -/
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
  [`PMSubstrate, `PMConstants, `PMFlavor, `PMHadrons, `PMHadronsDecay, `PMElementaryParticles,
   `PMElementaryParticlesDecay, `PMFermionConstants, `PMCosmology, `PMAtoms, `PMAction,
   `PMKAutomaton, `PersistenceMechanics, `E8PConstants]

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
  let e := mkApp (mkConst ``PMConstants.ConstantReport.value) (mkConst c)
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

end PMConstants.ConstantReport
