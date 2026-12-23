import PersistenceMechanics.DecayChannel
import ParticleAction.PhysicalUnits
import ParticleTransitions.MassiveWidth
import HadronTransitions.PionWidth
import HadronTransitions.ChargedCurrentRate
import HadronTransitions.KaonSemileptonic
import Mathlib.Tactic

/-! **Experimental/candidate module.**

# Particle channel inventory

A particle decay is a finite list of partial channels. Each rate is in electron
mass units and has a provenance label. `modeledLifetime` requires a positive
sum and a rate for every listed channel.
-/

noncomputable section
open HadronSubstrate HadronConstants
namespace HadronTransitions.ParticleChannels
open HadronSubstrate
open ParticleAction

open PersistenceMechanics.Decay

/-- Provenance label for a partial rate. -/
inductive RateStatus
  | e8
  | e8LeadingOrder
  | calibrated
  | modelInput
  | blocked
  deriving DecidableEq, Repr

structure ParticleChannel where
  name : String
  rate : ℝ
  status : RateStatus

/-- Sum of the listed rates, including any placeholders. -/
def totalRate (channels : List ParticleChannel) : ℝ :=
  PersistenceMechanics.Rates.parallelRate (channels.map ParticleChannel.rate)

/-- A channel's fraction of the listed rate sum. -/
def branching (channels : List ParticleChannel) (c : ParticleChannel) : ℝ :=
  c.rate / totalRate channels

/-- Reciprocal of the listed rate sum, in electron time units. -/
def totalLifetime (channels : List ParticleChannel) (h : 0 < totalRate channels) : ℝ :=
  PersistenceMechanics.Rates.meanLife (totalRate channels) h

theorem totalLifetime_pos (channels : List ParticleChannel)
    (h : 0 < totalRate channels) : 0 < totalLifetime channels h :=
  PersistenceMechanics.Rates.meanLife_pos h

/-- The modeled lifetime when every listed channel has a supplied or derived
rate and the sum is positive. -/
def modeledLifetime (channels : List ParticleChannel) : Option ℝ :=
  if channels.any (fun c => decide (c.status = .blocked)) then none
  else if h : 0 < totalRate channels then some (totalLifetime channels h) else none

/-- Recover a natural-unit width from an inverse width in seconds. -/
def rateFromSeconds (seconds : ℝ) : ℝ := PhysicalUnits.electronTime / seconds

theorem seconds_of_rateFromSeconds {seconds : ℝ} (hs : 0 < seconds) :
    PhysicalUnits.electronTime / rateFromSeconds seconds = seconds := by
  unfold rateFromSeconds
  field_simp [PhysicalUnits.electronTime_pos.ne', hs.ne']

/-! Muon and tau channels are rebuilt on the Tier Ladder rows (ParticleTransitions `DecayPremises`). -/

def pionMuonChannel : ParticleChannel :=
  ⟨"μ⁺ ν [γ]", rateFromSeconds ChargedCurrentRate.pionMuLifetimeSeconds, .modelInput⟩

theorem pion_muon_channel_seconds :
    PhysicalUnits.electronTime / pionMuonChannel.rate = ChargedCurrentRate.pionMuLifetimeSeconds :=
  seconds_of_rateFromSeconds (lt_trans (by norm_num) ChargedCurrentRate.pionMuLifetimeSeconds_bounds.1)

/-- The inclusive muonic partial width and the tree-level electronic channel. -/
noncomputable def pionChannels : List ParticleChannel :=
  [pionMuonChannel
  , ⟨"e⁺ ν", HadronTransitions.PionWidth.pionElectronWidthE8, .e8⟩
  ]

def kaonMuonChannel : ParticleChannel :=
  ⟨"μ⁺ ν [γ]", rateFromSeconds ChargedCurrentRate.kaonMuLifetimeSeconds, .modelInput⟩

theorem kaon_muon_channel_seconds :
    PhysicalUnits.electronTime / kaonMuonChannel.rate = ChargedCurrentRate.kaonMuLifetimeSeconds :=
  seconds_of_rateFromSeconds (lt_trans (by norm_num) ChargedCurrentRate.kaonMuLifetimeSeconds_bounds.1)

/-- The inclusive muonic partial width uses the supplied radiative factor.
The semileptonic `K_ℓ3` modes are E8 **leading order**
(unit form factor, `m_ℓ → 0`, E8 neutral-pion mass); the nonleptonic multibody
modes stay blocked on the bound-state matrix element. -/
noncomputable def kaonChannels : List ParticleChannel :=
  [kaonMuonChannel
  , ⟨"π⁺ π⁰", 0, .blocked⟩
  , ⟨"π⁺ π⁺ π⁻", 0, .blocked⟩
  , ⟨"π⁰ e⁺ ν", HadronTransitions.KaonSemileptonic.kaonL3Width, .e8LeadingOrder⟩
  , ⟨"π⁰ μ⁺ ν", HadronTransitions.KaonSemileptonic.kaonL3Width, .e8LeadingOrder⟩
  ]

theorem kaon_modeled_lifetime_eq_none : modeledLifetime kaonChannels = none := by
  simp [modeledLifetime, kaonChannels, kaonMuonChannel]

end HadronTransitions.ParticleChannels
