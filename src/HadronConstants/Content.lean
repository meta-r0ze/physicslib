import E8Substrate.ProtocolToll
import HadronAction.LightContent
import HadronAction.PionExecution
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
  norm_num [proposed, pion0_open, pionPlus_open, lineParts_pion0, lineParts_pionPlus]

/-- The closed zero-line slope is conditional on PM-5's bare totals.
The proton has no residual in that total after binding. Charging its
single return separately therefore subtracts one from content. -/
theorem nucleon_content :
    (proposed neutron).content - (proposed proton).content =
      ((lightDown neutron : ℝ) - lightDown proton) * ((sigma : ℝ) + chi) / 2 ∧
    (proposed proton).content + chargedReturns proton = 0 := by
  obtain ⟨_, _, _, _, hp, hn, _⟩ := lightDown_catalogue
  norm_num [proposed, neutron_closes, proton_closes, charged_switches.1,
    charged_switches.2.1, hp, hn, chargedReturns_proton, sigma, chi]

open ParticleConstants.BoundaryCredits E8Substrate.ProtocolToll in
/-- PM-5's boundary-distributed lift gives one domain per boundary
wire for p and one undivided domain for n. Treating all neutral position
wires as parallel repair channels instead would give a different credit.
The protocol law alone does not choose the Margin domains. -/
theorem margin_domains :
    (proposed proton).marginDivisor = (boundaryWires.card : ℝ) ∧
    (proposed neutron).marginDivisor = 1 ∧
    protocolCredit (fun _ : Fin positionWires.card => 1) ≠
      -(1 / (proposed neutron).marginDivisor) := by
  rw [identical_channels, coordinate_split_counts.1, coordinate_split_counts.2.1]
  norm_num [proposed, proton_closes, neutron_closes, charged_switches.1,
    charged_switches.2.1, chi_eq, D_eq]

/-- **The pion content flip term and the open-pair binding coupling are one object.** Under PM-5's
one symmetric flip per cycle and label symmetry (`pion_content`), the flip share is
`ChannelShares.unitShare`, and the light q q̄ binding Protocol's coupling
(`HadronAction.PionExecution.openPairBinding.J`) is that same share. -/
theorem pion_content_flip_coupling (f : Fin ChannelShares.quarkChannels → ℝ)
    (hs : ∀ σ : Equiv.Perm (Fin ChannelShares.quarkChannels), ∀ i, f (σ i) = f i)
    (ht : ∑ i, f i = 1) (i : Fin ChannelShares.quarkChannels) :
    (proposed pion0).content = -(Fintype.card (Fin chi × Fin sigma) : ℝ) +
        (HadronAction.PionExecution.openPairBinding).J.re ∧
      (HadronAction.PionExecution.openPairBinding).J = ((f i : ℝ) : ℂ) := by
  have hc := (pion_content f hs ht i).1
  have hflip := ChannelShares.unitShare_symmetric f hs ht i
  have hJ := HadronAction.PionExecution.openPairBinding_coupling
  refine ⟨?_, ?_⟩
  · rw [hc, hflip, hJ]
    simp
  · rw [hJ, hflip]

end HadronConstants.CompositeTemplate
