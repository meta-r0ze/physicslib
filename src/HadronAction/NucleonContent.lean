import HadronAction.LightContent
import ParticleConstants.LightPair
import ParticleConstants.BoundaryInterface

/-! # The nucleon's u→d operation difference

The closed nucleon contains a `u d` pair. Replacing its light `u` by a second `d` changes one
owned operation at the part's closing-time layer: `d` closes on both time orientations while `u`
closes on one (`ParticleAction.MassHop.closing_orientations`). Carried to the owned boundary's
streams (`ParticleConstants.LightPair.runStreams`, `down_runs_every_stream`), the extra `d` runs
exactly one more stream than the `u`.

That extra stream is priced by the boundary walk at `BoundaryInterface.streamPrice = π` per
refresh. It is not half of the seven-element interface support: `BoundaryInterface.interfaceSupport`
has the odd cardinality `σ + χ = 7`, and `Localization.unitEventCost` prices one coordinate
execution at one event, so no operation in the library has price `1/2` per support element. The
nucleon refresh inventory (`NucleonInventory.core`) also carries its stream prices as free
nonnegative symbols, so identifying that stream with the boundary price `π` is an additional
reading. This module records the owned operation difference and its price for the nucleon only;
the content coefficient in `CompositeTemplate.proposed` is not changed here.
-/

noncomputable section
namespace HadronAction.NucleonContent
open ParticleAction ParticleConstants HadronSubstrate HadronAction.HadronForm

/-- `u` closes on one time orientation; `d` closes on both. -/
theorem closing_orientation_cards (c : Fin 3) :
    (ParticleAction.MassHop.closingOrientations 1 (.inl (c, 0)) (.inr (.inl (c, 0)))).card = 1 ∧
      ParticleAction.MassHop.closingOrientations 1 (.inl (c, 1)) (.inr (.inl (c, 1))) =
        Finset.univ := by
  obtain ⟨_, hd, hu⟩ := ParticleAction.MassHop.closing_orientations c
  exact ⟨hu, hd⟩

/-- The closing orientations carried to boundary streams: `u` runs one stream, `d` both. -/
theorem runStreams_cards (e : Bool ≃ ParticleConstants.BoundaryInterface.Stream) (c : Fin 3) :
    (ParticleConstants.LightPair.runStreams e (.inl (c, 0)) (.inr (.inl (c, 0)))).card = 1 ∧
      ParticleConstants.LightPair.runStreams e (.inl (c, 1)) (.inr (.inl (c, 1))) =
        Finset.univ := by
  obtain ⟨hd, ⟨s, hs⟩, _⟩ := ParticleConstants.LightPair.down_runs_every_stream e c
  exact ⟨by rw [hs]; simp, hd⟩

/-- **Increment of changing one light `u` to `d`:** exactly one additional boundary stream run
per refresh. -/
theorem u_to_d_stream_increment_card
    (e : Bool ≃ ParticleConstants.BoundaryInterface.Stream) (c : Fin 3) :
    (ParticleConstants.LightPair.runStreams e (.inl (c, 1)) (.inr (.inl (c, 1))) \
        ParticleConstants.LightPair.runStreams e (.inl (c, 0)) (.inr (.inl (c, 0)))).card = 1 := by
  obtain ⟨_, ⟨s, hs⟩, _⟩ := ParticleConstants.LightPair.down_runs_every_stream e c
  rw [(ParticleConstants.LightPair.down_runs_every_stream e c).1, hs,
    Finset.sdiff_singleton_eq_erase]
  cases s <;> decide +kernel

/-- **Price of the u→d operation difference:** one extra boundary stream costs `π` per refresh
(`BoundaryInterface.streamPrice`). -/
theorem u_to_d_stream_cost
    (e : Bool ≃ ParticleConstants.BoundaryInterface.Stream) (c : Fin 3) :
    ∑ s ∈ ParticleConstants.LightPair.runStreams e (.inl (c, 1)) (.inr (.inl (c, 1))) \
        ParticleConstants.LightPair.runStreams e (.inl (c, 0)) (.inr (.inl (c, 0))),
        ParticleConstants.BoundaryInterface.streamPrice s = Real.pi := by
  obtain ⟨hd, ⟨s, hs⟩, _⟩ := ParticleConstants.LightPair.down_runs_every_stream e c
  rw [hd, hs, Finset.sdiff_singleton_eq_erase]
  cases s <;> simp [ParticleConstants.BoundaryInterface.streamPrice]

/-- The part's rest-slot count changes from two (`u`) to four (`d`), but no per-slot operation is
priced in the nucleon refresh inventory. -/
theorem rest_slot_gain :
    restSlots 1 = 4 ∧ restSlots 0 = 2 := by
  exact restSlots_eq.symm

/-- The derived extra-stream price is `π`, which is not `(σ + χ)/2 = 7/2`. -/
theorem stream_price_ne_half_support :
    Real.pi ≠ ((E8Substrate.E8Values.sigma : ℝ) + E8Substrate.E8Values.chi) / 2 := by
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  have hp : Real.pi < (3.5 : ℝ) := by linarith [Real.pi_lt_d20]
  norm_num at hp ⊢
  linarith

end HadronAction.NucleonContent
