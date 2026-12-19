import HadronAction.LightContent
import HadronConstants.CompositeTemplate

namespace HadronConstants.CompositeTemplate
open HadronSubstrate Composite HadronAction.HadronForm E8Substrate.E8Values

/-- PM-5, Conjugate Loop. Both kaons hold the same direction register
(StrangeCarrier.kaon_occupancy). MassHop.closing_orientations distinguishes
the light partner. The aligned and crossed prices are paper allocations.
After the common electric returns are removed from the crossed total,
the residual difference is fixed. No reduction of the colour space occurs. -/
theorem kaon_content :
    (proposed kaon0).content - (proposed kaonPlus).content =
    ((lightDown kaon0 : ℝ) - lightDown kaonPlus) *
      ((D : ℝ) * (sigma - Real.pi) - chi * ChannelShares.halfTurnShare +
        1 / Real.sqrt 2 + chargedReturns kaonPlus) := by
  obtain ⟨_, _, hk, hp, _⟩ := lightDown_catalogue
  simp only [proposed, kaon0_open, kaonPlus_open, lineParts_kaon0, lineParts_kaonPlus,
    charged_switches.2.2.2.2.1, charged_switches.2.2.2.2.2, hk, hp, chargedReturns_kaonPlus,
    Nat.cast_one, Nat.cast_zero, ↓reduceIte, Nat.one_ne_zero]
  ring

/-- PM-5's pion MAP reading removes one event per wire-boundary
incidence. Given its one flip per cycle and label symmetry, the leak
is forced by ChannelShares.unitShare_symmetric for either light loop. -/
theorem pion_content (f : Fin ChannelShares.quarkChannels → ℝ)
    (hs : ∀ σ : Equiv.Perm (Fin ChannelShares.quarkChannels), ∀ i, f (σ i) = f i)
    (ht : ∑ i, f i = 1) (i : Fin ChannelShares.quarkChannels) :
    (proposed pion0).content = -(Fintype.card (Fin chi × Fin sigma) : ℝ) + f i ∧
    (proposed pionPlus).content = (proposed pion0).content := by
  rw [ChannelShares.unitShare_symmetric f hs ht i,
    show Fintype.card (Fin chi × Fin sigma) = chi * sigma by decide +kernel]
  simp [proposed, pion0_open, pionPlus_open, lineParts_pion0, lineParts_pionPlus]

end HadronConstants.CompositeTemplate
