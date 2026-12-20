import E8Substrate.ProtocolToll
import HadronAction.LightContent
import HadronAction.PionExecution
import HadronAction.KaonExecution
import HadronAction.NucleonContent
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
single return separately therefore subtracts one from content.

This is not derived from the owned u→d operation: the only operation identified and priced by
the library that changes when one light `u` becomes a light `d` is the extra closing time
orientation/owned boundary stream, priced `π` per refresh (`HadronAction.NucleonContent.u_to_d_stream_cost`),
not half of the seven-element support (`stream_price_ne_half_support`). The charge return is
booked separately below in `boundary`; no owned operation has price `1/2` per support element. -/
theorem nucleon_content :
    (proposed neutron).content - (proposed proton).content =
      ((lightDown neutron : ℝ) - lightDown proton) * ((sigma : ℝ) + chi) / 2 ∧
    (proposed proton).content + chargedReturns proton = 0 := by
  obtain ⟨_, _, _, _, hp, hn, _⟩ := lightDown_catalogue
  norm_num [proposed, neutron_closes, proton_closes, charged_switches.1,
    charged_switches.2.1, hp, hn, chargedReturns_proton, sigma, chi]

/-- The proton/neutron boundary difference separates the stored content difference from the
charged-return term and the removed proton charge load; those are not extra-light-d content. -/
theorem nucleon_boundary_diff_decomp :
    boundary Composite.neutron (proposed Composite.neutron) -
        boundary Composite.proton (proposed Composite.proton) =
      ((proposed Composite.neutron).content - (proposed Composite.proton).content) -
        chargedReturns Composite.proton +
        ((E8Substrate.E8Values.D : ℝ) + 1 / E8Substrate.E8Values.D) *
          E8Constants.Values.alpha := by
  simp [boundary, proposed, neutron_closes, proton_closes, charged_switches.1,
    charged_switches.2.1, chargedReturns_proton]
  ring

/-- The stored half-support content `(σ+χ)/2` differs from the owned extra-stream price `π`. -/
theorem nucleon_content_perLightD_ne_stream_price :
    ((E8Substrate.E8Values.sigma : ℝ) + E8Substrate.E8Values.chi) / 2 ≠ Real.pi :=
  (HadronAction.NucleonContent.stream_price_ne_half_support).symm

/-- **The closed cover does not own the proton's single charged colour return.** The cover's
valid returns are the two orientation reads (`closed_cover_returns`), whereas the proton's
colour-blind electric reading has one valid colour return (`chargedReturns_proton`). The named
closed-cover terms are `covering = -πD` and `reference = -1/D`; neither is the `-1` content
offset. The cover word/held reading acts on port orientation, not on a colour state, and the
charged return is an interface operation (`ElectricReader.total_charge_not_partwise`). -/
theorem proton_cover_not_charged_return :
    (HadronAction.HadronForm.coverReturns HadronSubstrate.Composite.proton).card = 2 ∧
      chargedReturns HadronSubstrate.Composite.proton = 1 ∧
      covering HadronSubstrate.Composite.proton ≠ -1 ∧
      reference HadronSubstrate.Composite.proton ≠ -1 := by
  refine ⟨?_, chargedReturns_proton, ?_, ?_⟩
  · exact HadronAction.HadronForm.closed_cover_returns HadronAction.HadronForm.proton_closes
  · intro h
    have hc : covering HadronSubstrate.Composite.proton = -(Real.pi * (4 : ℝ)) := by
      simp [covering, HadronAction.HadronForm.proton_closes,
        E8Substrate.E8Values.D_eq]
    rw [hc] at h
    nlinarith [Real.pi_gt_d20]
  · intro h
    have hr : reference HadronSubstrate.Composite.proton = -(1 / (4 : ℝ)) := by
      simp [reference, HadronAction.HadronForm.proton_closes, Units.inverseD,
        E8Substrate.E8Values.D_eq]
    rw [hr] at h
    norm_num at h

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

/-- **The K⁰ content half-turn term is the kaon binding coupling.** The `−χ · halfTurnShare` term
of K⁰'s content uses the same object as `HadronAction.KaonExecution.strangeExchangeBinding.J`. -/
theorem kaon0_content_binding_coupling :
    (proposed kaon0).content =
      -(E8Substrate.E8Values.sigma : ℝ) +
        (E8Substrate.E8Values.D : ℝ) * (E8Substrate.E8Values.sigma : ℝ) -
        (E8Substrate.E8Values.chi : ℝ) *
          (HadronAction.KaonExecution.strangeExchangeBinding).J.re := by
  have hJ : (HadronAction.KaonExecution.strangeExchangeBinding).J =
      (HadronSubstrate.ChannelShares.halfTurnShare : ℂ) :=
    HadronAction.KaonExecution.strangeExchangeBinding_coupling
  rw [hJ]
  simp only [Complex.ofReal_re]
  norm_num [proposed, kaon0_open, lineParts_kaon0,
    HadronAction.HadronForm.charged_switches.2.2.2.2.2]
  ring

/-- The part of the kaon content difference not owned by the current binding/interface inventory. -/
noncomputable def kaonContentResidual : ℝ :=
  (E8Substrate.E8Values.D : ℝ) *
    ((E8Substrate.E8Values.sigma : ℝ) - Real.pi) + 1 / Real.sqrt 2

/-- **Owners of the kaon content difference.** `kaon_content` splits into the unowned residual
`D(σ−π)+1/√2`, the charged-return term on the interface line, and `−χ·J.re` on the binding
coupling. -/
theorem kaon_content_owner_decomp :
    (proposed kaon0).content - (proposed kaonPlus).content =
      kaonContentResidual + chargedReturns kaonPlus -
        (E8Substrate.E8Values.chi : ℝ) *
          (HadronAction.KaonExecution.strangeExchangeBinding).J.re := by
  obtain ⟨_, _, hk, hp, _⟩ := lightDown_catalogue
  have hdiff : ((lightDown kaon0 : ℝ) - lightDown kaonPlus) = 1 := by
    simp [hk, hp]
  have hJ : (HadronAction.KaonExecution.strangeExchangeBinding).J =
      (HadronSubstrate.ChannelShares.halfTurnShare : ℂ) :=
    HadronAction.KaonExecution.strangeExchangeBinding_coupling
  rw [kaon_content, hdiff, hJ]
  simp only [one_mul, Complex.ofReal_re, kaonContentResidual]
  ring

/-- The shared kaon binding coupling per refresh: `−χ·halfTurnShare`. -/
noncomputable def kaonSharedBinding : ℝ :=
  -(E8Substrate.E8Values.chi : ℝ) * HadronSubstrate.ChannelShares.halfTurnShare

/-- The shared open-meson charge load per refresh: `−(σ−χ)α/χ`. -/
noncomputable def kaonSharedChargeLoad : ℝ :=
  -(((E8Substrate.E8Values.sigma : ℝ) - E8Substrate.E8Values.chi) /
      E8Substrate.E8Values.chi) * E8Constants.Values.alpha

/-- The kaon content per extra light d after the shared binding and charge load are separated. -/
noncomputable def kaonContentPerLightD : ℝ :=
  kaonContentResidual + chargedReturns Composite.kaonPlus

theorem kaon_boundary0_eq :
    HadronConstants.CompositeTemplate.boundary Composite.kaon0
      (HadronConstants.CompositeTemplate.proposed Composite.kaon0) =
        (HadronConstants.CompositeTemplate.proposed Composite.kaon0).content := by
  simp [HadronConstants.CompositeTemplate.boundary,
    HadronAction.HadronForm.charged_switches.2.2.2.2.2]

theorem kaon0_content_eq_shared :
    (proposed kaon0).content =
      -(E8Substrate.E8Values.sigma : ℝ) +
        (E8Substrate.E8Values.D : ℝ) * (E8Substrate.E8Values.sigma : ℝ) +
        kaonSharedBinding := by
  rw [kaon0_content_binding_coupling]
  unfold kaonSharedBinding
  rw [HadronAction.KaonExecution.strangeExchangeBinding_coupling]
  simp only [Complex.ofReal_re]
  ring

theorem kaonPlus_boundary_eq :
    HadronConstants.CompositeTemplate.boundary Composite.kaonPlus
      (HadronConstants.CompositeTemplate.proposed Composite.kaonPlus) =
        -(E8Substrate.E8Values.sigma : ℝ) +
          (E8Substrate.E8Values.D : ℝ) * Real.pi - 1 / Real.sqrt 2 +
          kaonSharedChargeLoad := by
  unfold kaonSharedChargeLoad
  simp only [HadronConstants.CompositeTemplate.boundary,
    HadronConstants.CompositeTemplate.chargedReturns_kaonPlus,
    HadronConstants.CompositeTemplate.proposed,
    HadronAction.HadronForm.kaonPlus_open,
    HadronAction.HadronForm.lineParts_kaonPlus,
    HadronAction.HadronForm.charged_switches.2.2.2.2.1,
    ↓reduceIte, Nat.one_ne_zero]
  ring

/-- Old content difference = shared binding + content per light d. -/
theorem kaon_content_eq_shared_add :
    (proposed kaon0).content - (proposed kaonPlus).content =
      kaonSharedBinding + kaonContentPerLightD := by
  have h := kaon_content_owner_decomp
  have hB : kaonSharedBinding =
      -(E8Substrate.E8Values.chi : ℝ) *
        (HadronAction.KaonExecution.strangeExchangeBinding).J.re := by
    unfold kaonSharedBinding
    rw [HadronAction.KaonExecution.strangeExchangeBinding_coupling]
    simp
  unfold kaonContentPerLightD
  rw [h, hB]
  ring

/-- Consistent re-booked rest (boundary) for K⁰: shared hold/strange terms are in `open_cells`,
shared binding and charge load are here, then the content per extra light d. -/
noncomputable def kaonRebookedBoundary0 : ℝ :=
  kaonSharedBinding + kaonSharedChargeLoad + kaonContentPerLightD

/-- Consistent re-booked rest (boundary) for K⁺: same shared operations, charged term. -/
noncomputable def kaonRebookedBoundaryPlus : ℝ :=
  kaonSharedBinding + kaonSharedChargeLoad + chargedReturns Composite.kaonPlus

theorem kaon_rebooked_boundary_diff :
    kaonRebookedBoundary0 - kaonRebookedBoundaryPlus = kaonContentResidual := by
  unfold kaonRebookedBoundary0 kaonRebookedBoundaryPlus kaonContentPerLightD
  ring

theorem kaon_rebooked_boundary0_change :
    kaonRebookedBoundary0 -
        HadronConstants.CompositeTemplate.boundary Composite.kaon0
          (HadronConstants.CompositeTemplate.proposed Composite.kaon0) =
      kaonSharedChargeLoad + chargedReturns Composite.kaonPlus +
        (E8Substrate.E8Values.sigma : ℝ) -
          (E8Substrate.E8Values.D : ℝ) * Real.pi + 1 / Real.sqrt 2 := by
  rw [kaon_boundary0_eq, kaon0_content_eq_shared]
  unfold kaonRebookedBoundary0 kaonContentPerLightD kaonContentResidual
  ring

theorem kaon_rebooked_boundaryPlus_change :
    kaonRebookedBoundaryPlus -
        HadronConstants.CompositeTemplate.boundary Composite.kaonPlus
          (HadronConstants.CompositeTemplate.proposed Composite.kaonPlus) =
      kaonSharedBinding + chargedReturns Composite.kaonPlus +
        (E8Substrate.E8Values.sigma : ℝ) -
          (E8Substrate.E8Values.D : ℝ) * Real.pi + 1 / Real.sqrt 2 := by
  rw [kaonPlus_boundary_eq]
  unfold kaonRebookedBoundaryPlus
  ring

theorem kaon_content_perLightD_eq :
    kaonContentPerLightD =
      (E8Substrate.E8Values.D : ℝ) *
        ((E8Substrate.E8Values.sigma : ℝ) - Real.pi) + 1 / Real.sqrt 2 +
        chargedReturns Composite.kaonPlus := by
  unfold kaonContentPerLightD kaonContentResidual
  ring

/-- The pion content difference per extra light d is zero. -/
theorem pion_content_perLightD :
    (proposed pion0).content - (proposed pionPlus).content = 0 := by
  simp [proposed, pion0_open, pionPlus_open, lineParts_pion0, lineParts_pionPlus]

/-- The nucleon content difference per extra light d is `(σ + χ)/2`; this reads the supplied
content coefficients, while the owned u→d operation prices the extra closing stream at `π`. -/
theorem nucleon_content_perLightD :
    (proposed neutron).content - (proposed proton).content =
      ((E8Substrate.E8Values.sigma : ℝ) + E8Substrate.E8Values.chi) / 2 := by
  obtain ⟨_, _, _, _, hp, hn, _⟩ := lightDown_catalogue
  have h := nucleon_content.1
  have hd : (lightDown neutron : ℝ) - lightDown proton = 1 := by
    rw [hp, hn]; norm_num
  rw [hd] at h
  simpa [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq] using h

/-- The common hold + strange-step term of both kaon rows (`(χ + σ)` cells). -/
noncomputable def kaonSharedHold : ℝ :=
  ((E8Substrate.E8Values.chi : ℝ) +
      (E8Substrate.E8Values.sigma : ℝ) *
        (HadronAction.HadronForm.lineParts Composite.kaonPlus : ℝ)) *
    E8Substrate.geometricIndex

theorem kaon0_row_eq_shared_add_boundary :
    CompositeTemplate.row Composite.kaon0 (CompositeTemplate.proposed Composite.kaon0) =
      kaonSharedHold +
        CompositeTemplate.boundary Composite.kaon0
          (CompositeTemplate.proposed Composite.kaon0) := by
  rw [CompositeTemplate.open_cells (HadronAction.HadronForm.kaon0_open)
    (CompositeTemplate.proposed Composite.kaon0)]
  simp [kaonSharedHold, CompositeTemplate.rest, CompositeTemplate.reference,
    CompositeTemplate.binding, CompositeTemplate.margin, CompositeTemplate.proposed,
    HadronAction.HadronForm.kaon0_open, HadronAction.HadronForm.lineParts_kaon0,
    HadronAction.HadronForm.lineParts_kaonPlus]

theorem kaonPlus_row_eq_shared_add_boundary :
    CompositeTemplate.row Composite.kaonPlus (CompositeTemplate.proposed Composite.kaonPlus) =
      kaonSharedHold +
        CompositeTemplate.boundary Composite.kaonPlus
          (CompositeTemplate.proposed Composite.kaonPlus) := by
  rw [CompositeTemplate.open_cells (HadronAction.HadronForm.kaonPlus_open)
    (CompositeTemplate.proposed Composite.kaonPlus)]
  simp [kaonSharedHold, CompositeTemplate.rest, CompositeTemplate.reference,
    CompositeTemplate.binding, CompositeTemplate.margin, CompositeTemplate.proposed,
    HadronAction.HadronForm.kaonPlus_open, HadronAction.HadronForm.lineParts_kaonPlus]

theorem kaon_rebooked_boundaryPlus_change_pos :
    0 < kaonRebookedBoundaryPlus -
      CompositeTemplate.boundary Composite.kaonPlus
        (CompositeTemplate.proposed Composite.kaonPlus) := by
  rw [kaon_rebooked_boundaryPlus_change]
  unfold kaonSharedBinding
  unfold HadronSubstrate.ChannelShares.halfTurnShare
    HadronSubstrate.ChannelShares.quarkChannels
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  have hpi := Real.pi_lt_d2
  have hsqrt : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hC : CompositeTemplate.chargedReturns Composite.kaonPlus = 9 :=
    CompositeTemplate.chargedReturns_kaonPlus
  rw [hC]
  norm_num
  have hlin : 2 * (Real.pi / 14) + 4 * Real.pi < 14 := by nlinarith [hpi]
  linarith [hsqrt, hlin]

theorem kaon_rebooked_boundary0_change_pos :
    0 < kaonRebookedBoundary0 -
      CompositeTemplate.boundary Composite.kaon0
        (CompositeTemplate.proposed Composite.kaon0) := by
  rw [kaon_rebooked_boundary0_change]
  unfold kaonSharedChargeLoad
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  have hpi := Real.pi_lt_d2
  have hsqrt : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have ha := E8Constants.Values.alpha_bounds
  have hC : CompositeTemplate.chargedReturns Composite.kaonPlus = 9 :=
    CompositeTemplate.chargedReturns_kaonPlus
  rw [hC]
  norm_num
  have hlin : (3 / 2) * E8Constants.Values.alpha +
      2 * (Real.pi / 14) + 4 * Real.pi < 14 := by
    nlinarith [hpi, ha.1, ha.2]
  linarith [hsqrt, hlin]

end HadronConstants.CompositeTemplate
