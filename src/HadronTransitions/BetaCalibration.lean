import ParticleTransitions.BetaLattice
import HadronConstants.CompositeMasses
import ParticleTransitions.Widths
import ParticleAction.SharedUnits
import ParticleAction.SharedUnits
import E8Substrate.E8Values
import Mathlib.Tactic
import ParticleSubstrate.TypedModes

/-! **Experimental/candidate module.** Not part of `certifiedMass`.

# Beta hazard from the E8 weak link

The finite spectral beta rate is

```
rate = h · f,
```

where `f` is the spectral open-weight fraction and `h = β·c0` is the substrate
weak-transition hazard.  The candidate E8 calibration is

```
h = G_F²/(σ−χ) = G_F²/3,
```

with `G_F` the E8-derived Fermi constant in `m_e⁻²` and `σ−χ` the interaction
remainder.  This is a candidate, not a fitted number.
-/

noncomputable section
open HadronConstants
namespace HadronTransitions
open HadronSubstrate
open ParticleAction

open E8Substrate

/-- Squared weak contact amplitude, in `m_e⁻⁴`. -/
def weakAmplitudeSquared : ℝ := (E8Constants.Values.fermi 1) ^ 2

theorem weakAmplitudeSquared_pos : 0 < weakAmplitudeSquared := by
  unfold weakAmplitudeSquared
  exact sq_pos_of_pos ParticleAction.SharedUnits.fermiME_pos

/-- One weak transition channel: the interaction remainder `σ−χ = 3`. -/
def weakChannelCost : ℝ :=
  1 / (((E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi : Nat)) : ℝ)

theorem weakChannelCost_eq : weakChannelCost = 1 / 3 := by
  unfold weakChannelCost
  norm_num [E8Substrate.E8Values.sigma, E8Substrate.E8Values.chi,
    E8Substrate.baseline]

theorem weakChannelCost_pos : 0 < weakChannelCost := by
  rw [weakChannelCost_eq]
  norm_num

/-- Candidate E8 beta hazard: squared weak amplitude times the channel cost. -/
def betaHazardE8 : ℝ := weakAmplitudeSquared * weakChannelCost

theorem betaHazardE8_eq :
    betaHazardE8 = (E8Constants.Values.fermi 1) ^ 2 / 3 := by
  unfold betaHazardE8 weakAmplitudeSquared weakChannelCost
  norm_num [E8Substrate.E8Values.sigma, E8Substrate.E8Values.chi,
    E8Substrate.baseline]
  ring

theorem betaHazardE8_pos : 0 < betaHazardE8 := by
  unfold betaHazardE8
  exact mul_pos weakAmplitudeSquared_pos weakChannelCost_pos

/-- Broad certified enclosure of the E8 beta hazard. -/
theorem betaHazardE8_bounds :
    (2.8e-24 : ℝ) < betaHazardE8 ∧ betaHazardE8 < 3.42e-24 := by
  rw [betaHazardE8_eq]
  have h := ParticleAction.SharedUnits.fermiME_bounds
  constructor <;> nlinarith [h.1, h.2]

/-- Lifetime from a hazard and a spectral fraction. -/
def betaLifetimeFromFraction (h f : ℝ) : ℝ := 1 / (h * f)

theorem betaLifetimeFromFraction_pos {h f : ℝ} (hh : 0 < h) (hf : 0 < f) :
    0 < betaLifetimeFromFraction h f := by
  unfold betaLifetimeFromFraction
  positivity

/-- Candidate neutron lifetime from the E8 hazard and a spectral fraction. -/
def betaNeutronLifetimeE8 (f : ℝ) : ℝ :=
  betaLifetimeFromFraction betaHazardE8 f

theorem betaNeutronLifetimeE8_pos {f : ℝ} (hf : 0 < f) :
    0 < betaNeutronLifetimeE8 f :=
  betaLifetimeFromFraction_pos betaHazardE8_pos hf

end HadronTransitions
/-! ## Finite weak transition operator (formerly `WeakTransition`)

The interaction remainder `σ−χ = 3` supplies the three internal weak channels.
The supplied channel identity has equal normalized trace in each canonical
typed class chart. This does not derive relative carrier amplitudes or prices.  A transition
distributes one contact amplitude `G` equally over those channels.  The operator
is diagonal in the channel label; its squared trace is the per-tick hazard.

This is the finite operator model behind `BetaCalibration.betaHazardE8`.
-/

noncomputable section
namespace HadronTransitions
open HadronSubstrate
open ParticleAction

/-- The `σ−χ = 3` internal weak channels. -/
abbrev WeakChannel : Type := Fin (E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi)

theorem weakChannel_card : Fintype.card WeakChannel = 3 := by
  unfold WeakChannel
  norm_num [E8Substrate.E8Values.sigma, E8Substrate.E8Values.chi,
    E8Substrate.baseline]

/-- Amplitude carried by one internal weak channel. -/
def weakChannelAmplitude (G : ℝ) : ℝ :=
  G / (((E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi : Nat)) : ℝ)

/-- Diagonal finite weak transition operator. -/
def weakTransitionOperator (G : ℝ) : WeakChannel → ℝ :=
  fun _ => weakChannelAmplitude G

/-- Per-tick weak hazard: squared operator trace over the internal channels. -/
def weakTransitionHazard (G : ℝ) : ℝ :=
  ∑ c : WeakChannel, (weakTransitionOperator G c) ^ 2

theorem weakChannelAmplitude_eq (G : ℝ) : weakChannelAmplitude G = G / 3 := by
  unfold weakChannelAmplitude
  norm_num [E8Substrate.E8Values.sigma, E8Substrate.E8Values.chi,
    E8Substrate.baseline]

/-- **The channel sum reduces to `G²/(σ−χ)`.** -/
theorem weakTransitionHazard_eq (G : ℝ) :
    weakTransitionHazard G = G ^ 2 / 3 := by
  unfold weakTransitionHazard weakTransitionOperator weakChannelAmplitude
  norm_num [WeakChannel, E8Substrate.E8Values.sigma, E8Substrate.E8Values.chi,
    E8Substrate.baseline]
  ring

theorem weakTransitionHazard_pos (G : ℝ) (hG : G ≠ 0) :
    0 < weakTransitionHazard G := by
  rw [weakTransitionHazard_eq]
  positivity

/-- Instantiate the operator with the E8 weak amplitude. -/
def weakHazardFromAmplitude : ℝ := weakTransitionHazard (E8Constants.Values.fermi 1)

theorem weakHazardFromAmplitude_eq :
    weakHazardFromAmplitude = betaHazardE8 := by
  unfold weakHazardFromAmplitude betaHazardE8 weakAmplitudeSquared weakChannelCost
  rw [weakTransitionHazard_eq]
  norm_num [E8Substrate.E8Values.sigma, E8Substrate.E8Values.chi,
    E8Substrate.baseline]
  ring

/-- A normalized three-channel weak current state. -/
def weakCurrent (psi : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun c => (1 / 3) * psi c

/-- Squared current weight over the three channels. -/
def weakCurrentWeight (psi : Fin 3 → ℝ) : ℝ :=
  ∑ c, (weakCurrent psi c) ^ 2

theorem weakCurrentWeight_eq (psi : Fin 3 → ℝ)
    (h : ∑ c, (psi c) ^ 2 = 3) :
    weakCurrentWeight psi = 1 / 3 := by
  unfold weakCurrentWeight weakCurrent
  calc
    ∑ c, ((1 / 3) * psi c) ^ 2 = (1 / 3 : ℝ) ^ 2 * ∑ c, (psi c) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = 1 / 3 := by rw [h]; norm_num

/-- Hazard from the normalized current and contact amplitude `G`. -/
def weakHazardFromCurrent (G : ℝ) (psi : Fin 3 → ℝ) : ℝ :=
  G ^ 2 * weakCurrentWeight psi

theorem weakHazardFromCurrent_eq (G : ℝ) (psi : Fin 3 → ℝ)
    (h : ∑ c, (psi c) ^ 2 = 3) :
    weakHazardFromCurrent G psi = G ^ 2 / 3 := by
  unfold weakHazardFromCurrent
  rw [weakCurrentWeight_eq psi h]
  ring

/-- Actual finite current entries: one unit per carrier channel.  The three
carrier sectors are isometric (the canonical `TypedModes.onSites` identity). -/
def weakCurrentEntries : Fin 3 → ℝ := fun _ => 1

theorem weakCurrentEntries_norm :
    ∑ c, (weakCurrentEntries c) ^ 2 = 3 := by
  simp [weakCurrentEntries]

/-- The unit-entry current gives the E8 channel hazard `G²/3`. -/
theorem weakHazardFromEntries_eq (G : ℝ) :
    weakHazardFromCurrent G weakCurrentEntries = G ^ 2 / 3 :=
  weakHazardFromCurrent_eq G weakCurrentEntries weakCurrentEntries_norm

open ParticleSubstrate.TypedModes

/-- The canonical typed identity; this is not a derived relative carrier rate. -/
private theorem typed_identity (c : Fin 3) : onSites c (1 : Matrix E8Action.ConcreteFermion.Sites _ ℂ)=1 := by
 simp [onSites,liftInternal]

/-- Normalized trace of the typed identity on channel `c`. -/
noncomputable def weakCarrierEntry (c : Fin 3) : ℂ :=
  (1 / (Fintype.card (Mode c) : ℂ)) *
    Matrix.trace (onSites c (1 : Matrix E8Action.ConcreteFermion.Sites _ ℂ))

/-- The typed identity makes every normalized channel entry one. -/
theorem weakCarrierEntry_eq_one (c : Fin 3) : weakCarrierEntry c = 1 := by
  unfold weakCarrierEntry
  rw [typed_identity, Matrix.trace_one]
  have hcard : (Fintype.card (Mode c) : ℂ) ≠ 0 := by
    rw [mode_card]
    norm_num
  field_simp [hcard]

/-- Real channel entry extracted from the carrier trace. -/
noncomputable def weakCarrierEntryReal (c : Fin 3) : ℝ :=
  (weakCarrierEntry c).re

theorem weakCarrierEntryReal_eq_one (c : Fin 3) :
    weakCarrierEntryReal c = 1 := by
  unfold weakCarrierEntryReal
  rw [weakCarrierEntry_eq_one]
  norm_num

/-- The actual carrier entries are the unit entries used by the finite operator. -/
theorem weakCarrierEntries_eq :
    weakCarrierEntryReal = weakCurrentEntries := by
  funext c
  rw [weakCarrierEntryReal_eq_one]
  rfl

/-- The weak carrier operator on a carrier state space. -/
noncomputable def weakCarrierOperator (c : Fin 3) :
    Matrix (Mode c) (Mode c) ℂ :=
  onSites c (1 : Matrix E8Action.ConcreteFermion.Sites _ ℂ)

/-- The typed identity makes the operator the identity. -/
theorem weakCarrierOperator_eq_one (c : Fin 3) :
    weakCarrierOperator c = 1 :=
  typed_identity c

/-- Actual operator entries: diagonal one, off-diagonal zero. -/
theorem weakCarrierOperator_apply (c : Fin 3)
    (i j : Mode c) :
    weakCarrierOperator c i j = if i = j then 1 else 0 := by
  rw [weakCarrierOperator_eq_one, Matrix.one_apply]

/-- The normalized trace entry is exactly the diagonal operator entry. -/
theorem weakCarrierEntry_eq_diagonal (c : Fin 3)
    (i : Mode c) :
    weakCarrierOperator c i i = 1 := by
  rw [weakCarrierOperator_apply]
  simp

/-- Operator-derived channel entry: a diagonal matrix element of the carrier
weak operator. -/
noncomputable def weakOperatorEntry (c : Fin 3) : ℝ := weakCarrierEntryReal c

theorem weakOperatorEntry_eq_one (c : Fin 3) : weakOperatorEntry c=1 :=
 weakCarrierEntryReal_eq_one c

/-- The operator-derived entries are exactly `weakCurrentEntries`. -/
theorem weakOperatorEntry_eq_entries :
    weakOperatorEntry = weakCurrentEntries := by
  funext c
  rw [weakOperatorEntry_eq_one]
  rfl

/-- Off-diagonal carrier entries vanish. -/
theorem weakCarrierOperator_offdiag_zero (c : Fin 3)
    {i j : Mode c} (h : i ≠ j) :
    weakCarrierOperator c i j = 0 := by
  rw [weakCarrierOperator_apply]
  simp [h]

end HadronTransitions