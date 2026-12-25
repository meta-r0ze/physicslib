import HadronAction.HadronForm
import ParticleConstants.Localization
import ParticleConstants.RegulationForcing

/-!
# The closed hold: tier-indexed regulation and the one-cycle area cone

This module gives the composite its own FC `SupportRule` instance. Regulation is tier by tier
(FC `RegulationForcing.forced_fresh_bounded`): every composite regulates configuration at tier 1;
the specified closed-boundary cutoff admits tier 2. Zero-flux transfer is compatible with this
reading (`NucleonInterface.no_flux_admissible`); it does not derive a displacement law.
A closed composite reaches dimension 2; an open one stops at 1.

* `topTier x`: 2 for a closed composite, 1 for an open one.
* `admitted x`: the geometrically supported displacements up to `topTier x`.
* `regulates x`: the fresh tier layer: unit at 0, configuration at 1, boundary at 2 for a closed
  composite.
* `regulates_support`: the composite's regulation satisfies FC's `SupportRule`.
* `regulates_forced`: under `TierPersistence`, `fresh` at each tier up to `topTier x` is the
  dimension-`n` layer; bounded displacement admission is proved from `admitted`.
* `closed_hold_card`: the dimension-2 held region of one cycle is FC's `Localization.held` at tier
  2, the area cone `{t < Δ, |x| ≤ t}`, with `Δ²` events.

Cited reading: `TierPersistence` (as in FC). The cutoff and geometric support are encoded in
`topTier` and `admitted`; bounded coverage follows by unfolding them. No-flux admissibility
motivates the closed-boundary reading but does not prove full independent displacement admission.
-/

noncomputable section
open HadronSubstrate
namespace HadronAction.ClosedHold
open ParticleConstants.SupportDimension ParticleConstants.RegulationForcing
open E8Substrate.E8Values HadronForm

/-- The top regulated tier: 2 for a closed composite, 1 for an open one. -/
def topTier (x : Composite) : ℕ := if Closes x then 2 else 1

/-- The admitted displacements: every geometrically supported coordinate up to `topTier x`. -/
def admitted (x : Composite) : Increment := fun n =>
  if n ≤ topTier x then
    Finset.univ.filter (fun c => geometricDimension (kind c) ≤ n)
  else ∅

/-- The fresh tier layer: unit at 0, configuration at 1, boundary at 2 for a closed composite. -/
def regulates (x : Composite) : Increment := fun n =>
  if n = 0 then unitCoordinates
  else if n = 1 then configurations
  else if n = 2 ∧ Closes x then boundaries
  else ∅

/-- The held dimension read through FC's cone identification. -/
def heldDim (_x : Composite) : ℕ → ℕ := fun n => n

/-- The closed surface a closed composite owns at its boundary tier: the sphere. -/
def surfaceOf (x : Composite) : ℕ → Option E8Substrate.ImpedanceTerms.ClosedSurface :=
  fun n => if n = 2 ∧ Closes x then some (.orientable 0) else none

theorem boundaries_kind : ∀ c ∈ boundaries, kind c = .boundary := by decide +kernel

theorem configurations_kind : ∀ c ∈ configurations, kind c = .configuration := by decide +kernel

theorem boundaries_nonempty : boundaries.Nonempty :=
  Finset.card_pos.mp (by rw [family_counts.2.2, chi_eq]; norm_num)

theorem configurations_nonempty : configurations.Nonempty :=
  Finset.card_pos.mp (by rw [family_counts.2.1, sigma_eq]; norm_num)

theorem geometric_typing : SupportTyping geometricDimension := ⟨rfl, rfl, rfl, rfl⟩

/-- **The composite's regulation satisfies FC's support rule.** -/
theorem regulates_support (x : Composite) :
    SupportRule geometricDimension (heldDim x) (surfaceOf x) (regulates x) := by
  intro n c hc
  by_cases h0 : n = 0
  · subst n
    simp only [regulates, ite_true, unitCoordinates, Finset.mem_singleton] at hc
    subst hc
    simp [heldDim, kind, geometricDimension, surfaceOf]
  by_cases h1 : n = 1
  · subst n
    simp only [regulates, ite_true, h0, ite_false] at hc
    simp [heldDim, surfaceOf, configurations_kind c hc, geometricDimension]
  by_cases h2 : n = 2
  · subst n
    by_cases hx : Closes x
    · simp only [regulates, ite_true, h0, h1, hx, and_self] at hc
      simp [heldDim, surfaceOf, hx, boundaries_kind c hc, geometricDimension]
    · simp [regulates, h0, h1, hx] at hc
  · have hz : regulates x n = ∅ := by simp [regulates, h0, h1, h2]
    rw [hz] at hc
    simp at hc

/-- Every supported displacement is admitted through the composite's top tier.
This is coverage of the specified support, not a derivation of the physical cutoff. -/
theorem admitted_covers (x : Composite) (n : ℕ) (hn : n ≤ topTier x) :
    eligible geometricDimension (heldDim x) n ⊆ admitted x n := by
  unfold admitted
  rw [ite_eq_left hn]
  exact fun _ hc => hc

/-- **Fresh regulation at an admitted tier.** No admission above the target tier is required. -/
theorem regulates_forced (x : Composite) (n : ℕ) (hn : n ≤ topTier x)
    (hp : TierPersistence channels (regulates x) (admitted x)) :
    fresh channels (regulates x) n =
      Finset.univ.filter (fun c => geometricDimension (kind c) = n ∧ c ∉ channels) := by
  have hd : ConeDimensionIdentification (heldDim x) := fun _ => rfl
  exact forced_fresh_bounded hd (regulates_support x) n
    (fun m hm => admitted_covers x m (hm.trans hn)) hp

/-- **At tier 2 a closed composite's fresh set is the boundary layer.** -/
theorem closed_regulates_boundary {x : Composite} (hx : Closes x)
    (hp : TierPersistence channels (regulates x) (admitted x)) :
    fresh channels (regulates x) 2 =
      Finset.univ.filter (fun c => geometricDimension (kind c) = 2 ∧ c ∉ channels) :=
  regulates_forced x 2 (by simp [topTier, hx]) hp

/-- **At tier 1 an open composite's fresh set is the configuration layer.** -/
theorem open_regulates_configuration {x : Composite} (hx : ¬ Closes x)
    (hp : TierPersistence channels (regulates x) (admitted x)) :
    fresh channels (regulates x) 1 =
      Finset.univ.filter (fun c => geometricDimension (kind c) = 1 ∧ c ∉ channels) :=
  regulates_forced x 1 (by simp [topTier, hx]) hp

/-- **A closed composite reaches dimension 2.** -/
theorem closes_holds_area {x : Composite} (hx : Closes x) : topTier x = 2 ∧ heldDim x 2 = 2 := by
  simp [topTier, heldDim, hx]

/-- **An open composite stops at dimension 1.** -/
theorem open_holds_line' {x : Composite} (hx : ¬ Closes x) : topTier x = 1 ∧ heldDim x 1 = 1 := by
  simp [topTier, heldDim, hx]

/-- **The dimension-2 region of one cycle is the `Δ²` cone.** FC's held region at tier 2 is the
area cone `{t < Δ, |x| ≤ t}`; it has `CausalCone.causalCone = Δ²` events. -/
theorem closed_hold_card (shape : E8Substrate.PersistenceCounts.CausalCones.Shape) :
    (ParticleConstants.Localization.held shape 2).card = CausalCone.causalCone := by
  rw [CausalCone.causalCone_eq_sq]
  have h : ParticleConstants.Localization.held shape 2 =
      ParticleConstants.Localization.areaCone shape Delta := by
    unfold ParticleConstants.Localization.held ParticleConstants.Localization.heldAt
    rfl
  rw [h, ParticleConstants.Localization.area_card]

/-- The nucleons close and reach dimension 2; the mesons stop at 1. -/
theorem nucleons_hold_area :
    topTier Composite.proton = 2 ∧ topTier Composite.neutron = 2 := by
  simp [topTier, proton_closes, neutron_closes]

theorem mesons_hold_line :
    topTier Composite.pion0 = 1 ∧ topTier Composite.pionPlus = 1 ∧
      topTier Composite.kaon0 = 1 ∧ topTier Composite.kaonPlus = 1 := by
  simp [topTier, pion0_open, pionPlus_open, kaon0_open, kaonPlus_open]

end HadronAction.ClosedHold
