import PMHadrons.HadronForm
import PMFermionConstants.Localization
import PMFermionConstants.RegulationForcing

/-!
# The closed hold: tier-indexed regulation and the one-cycle area cone

This module gives the composite its own FC `SupportRule` instance. Regulation is tier by tier
(FC `RegulationForcing.forced_fresh`): every composite regulates configuration at tier 1; owning the
sphere (`NucleonInterface.no_flux_admissible`) admits the boundary at tier 2. A closed composite
reaches dimension 2; an open one stops at 1.

* `topTier x`: 2 for a closed composite, 1 for an open one.
* `admitted x`: the geometrically supported displacements up to `topTier x`.
* `regulates x`: the fresh tier layer: unit at 0, configuration at 1, boundary at 2 for a closed
  composite.
* `regulates_support`: the composite's regulation satisfies FC's `SupportRule`.
* `regulates_forced`: under the cited `SupportedDisplaceable` and `TierPersistence` readings,
  `fresh` at tier `n` is the dimension-`n` layer.
* `closed_hold_card`: the dimension-2 held region of one cycle is FC's `Localization.held` at tier
  2, the area cone `{t < Δ, |x| ≤ t}`, with `Δ²` events.

Cited reading: `TierPersistence` (as in FC). `SupportedDisplaceable` is kept explicit because
`admitted x` stops above `topTier x`; the forcing in the text covers the tiers in that range.
-/

noncomputable section
namespace PMHadrons.ClosedHold
open PMFermionConstants.SupportDimension PMFermionConstants.RegulationForcing
open PMSubstrate.E8Values HadronForm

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
def surfaceOf (x : Composite) : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface :=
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

/-- **The fresh regulated set at each tier.** Under the cited `SupportedDisplaceable` and
`TierPersistence` readings, FC's forcing gives the dimension-`n` layer. -/
theorem regulates_forced (x : Composite) (n : ℕ)
    (ha : SupportedDisplaceable geometricDimension (heldDim x) (admitted x))
    (hp : TierPersistence channels (regulates x) (admitted x)) :
    fresh channels (regulates x) n =
      Finset.univ.filter (fun c => geometricDimension (kind c) = n ∧ c ∉ channels) := by
  have hd : ConeDimensionIdentification (heldDim x) := fun _ => rfl
  exact forced_fresh hd (regulates_support x) ha hp n

/-- **At tier 2 a closed composite's fresh set is the boundary layer.** -/
theorem closed_regulates_boundary {x : Composite} (hx : Closes x)
    (ha : SupportedDisplaceable geometricDimension (heldDim x) (admitted x))
    (hp : TierPersistence channels (regulates x) (admitted x)) :
    fresh channels (regulates x) 2 =
      Finset.univ.filter (fun c => geometricDimension (kind c) = 2 ∧ c ∉ channels) :=
  have _ : Closes x := hx
  regulates_forced x 2 ha hp

/-- **At tier 1 an open composite's fresh set is the configuration layer.** -/
theorem open_regulates_configuration {x : Composite} (hx : ¬ Closes x)
    (ha : SupportedDisplaceable geometricDimension (heldDim x) (admitted x))
    (hp : TierPersistence channels (regulates x) (admitted x)) :
    fresh channels (regulates x) 1 =
      Finset.univ.filter (fun c => geometricDimension (kind c) = 1 ∧ c ∉ channels) :=
  have _ : ¬ Closes x := hx
  regulates_forced x 1 ha hp

/-- **A closed composite reaches dimension 2.** -/
theorem closes_holds_area {x : Composite} (hx : Closes x) : topTier x = 2 ∧ heldDim x 2 = 2 := by
  simp [topTier, heldDim, hx]

/-- **An open composite stops at dimension 1.** -/
theorem open_holds_line' {x : Composite} (hx : ¬ Closes x) : topTier x = 1 ∧ heldDim x 1 = 1 := by
  simp [topTier, heldDim, hx]

/-- **The dimension-2 region of one cycle is the `Δ²` cone.** FC's held region at tier 2 is the
area cone `{t < Δ, |x| ≤ t}`; it has `NucleonBase.causalCone = Δ²` events. -/
theorem closed_hold_card (shape : PMSubstrate.PersistenceCounts.CausalCones.Shape) :
    (PMFermionConstants.Localization.held shape 2).card = NucleonBase.causalCone := by
  rw [NucleonBase.causalCone_eq_sq]
  have h : PMFermionConstants.Localization.held shape 2 =
      PMFermionConstants.Localization.areaCone shape Delta := by
    unfold PMFermionConstants.Localization.held PMFermionConstants.Localization.heldAt
    rfl
  rw [h, PMFermionConstants.Localization.area_card]

/-- The nucleons close and reach dimension 2; the mesons stop at 1. -/
theorem nucleons_hold_area :
    topTier Composite.proton = 2 ∧ topTier Composite.neutron = 2 := by
  simp [topTier, proton_closes, neutron_closes]

theorem mesons_hold_line :
    topTier Composite.pion0 = 1 ∧ topTier Composite.pionPlus = 1 ∧
      topTier Composite.kaon0 = 1 ∧ topTier Composite.kaonPlus = 1 := by
  simp [topTier, pion0_open, pionPlus_open, kaon0_open, kaonPlus_open]

end PMHadrons.ClosedHold
