import E8Substrate.ProtocolToll
import HadronAction.LightContent
import HadronAction.PionExecution
import HadronAction.KaonExecution
import HadronConstants.CompositeTemplate

namespace HadronConstants.CompositeTemplate
open HadronSubstrate Composite HadronAction.HadronForm E8Substrate.E8Values

/-- The content per extra light d on a closed or line-bearing composite is half the held
coordinate support `σ + χ`; on an open line-free composite it is zero. -/
theorem contentPerExtraLightD_active {x : Composite} (h : Closes x ∨ 0 < lineParts x) :
    contentPerExtraLightD x = ((sigma : ℝ) + chi) / 2 := by
  simp [contentPerExtraLightD, h]

theorem contentPerExtraLightD_inactive {x : Composite}
    (h : ¬ Closes x ∧ ¬ 0 < lineParts x) :
    contentPerExtraLightD x = 0 := by
  simp [contentPerExtraLightD, h.1, h.2]

/-- The pion's content is the chiral-leak share; it has no extra-light-d term because the open
pion owns neither closed support nor a line part. -/
theorem pion_content (f : Fin ChannelShares.quarkChannels → ℝ)
    (hs : ∀ σ : Equiv.Perm (Fin ChannelShares.quarkChannels), ∀ i, f (σ i) = f i)
    (ht : ∑ i, f i = 1) (i : Fin ChannelShares.quarkChannels) :
    (proposed pion0).content = -(Fintype.card (Fin chi × Fin sigma) : ℝ) + f i ∧
    (proposed pionPlus).content = (proposed pion0).content := by
  rw [ChannelShares.unitShare_symmetric f hs ht i,
    show Fintype.card (Fin chi × Fin sigma) = chi * sigma by decide +kernel]
  norm_num [proposed, pion0_open, pionPlus_open, lineParts_pion0, lineParts_pionPlus]

/-- **The pion content flip term and the open-pair binding coupling are one object.** -/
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

theorem pion_content_perLightD :
    (proposed pion0).content - (proposed pionPlus).content =
      contentPerExtraLightD Composite.pion0 := by
  simp [proposed, pion0_open, pionPlus_open, lineParts_pion0, lineParts_pionPlus,
    contentPerExtraLightD]

/-- **Closed support owner.** The owned interface support has cardinality `σ + χ = 7`
(`BoundaryInterface.interface_leg_count`); one extra closing orientation carries half of it. -/
theorem closed_content_support {n : ℕ} (hn : 1 ≤ n) :
    ((ParticleConstants.BoundaryInterface.interfaceSupport true n).card : ℝ) / 2 =
      ((sigma : ℝ) + chi) / 2 := by
  have h := ParticleConstants.BoundaryInterface.interface_leg_count hn
  rw [h.2.1]
  push_cast
  ring

theorem neutron_content_support {n : ℕ} (hn : 1 ≤ n) :
    ((ParticleConstants.BoundaryInterface.interfaceSupport true n).card : ℝ) / 2 =
      contentPerExtraLightD Composite.neutron := by
  rw [closed_content_support hn]
  simp [contentPerExtraLightD, neutron_closes]

/-- **The nucleon content per extra light d is half the owned interface support.** The proton
content is the charged-return offset `−1`; the neutron adds `contentPerExtraLightD`. -/
theorem nucleon_content :
    (proposed neutron).content - (proposed proton).content =
      ((lightDown neutron : ℝ) - lightDown proton) * contentPerExtraLightD neutron ∧
    (proposed proton).content + chargedReturns proton = 0 := by
  obtain ⟨_, _, _, _, hp, hn, _⟩ := lightDown_catalogue
  constructor
  · norm_num [proposed, neutron_closes, proton_closes, charged_switches.1,
      charged_switches.2.1, hp, hn, contentPerExtraLightD]
  · norm_num [proposed, proton_closes, charged_switches.1, chargedReturns_proton]

/-- The nucleon content difference per extra light d is `(σ + χ)/2`. -/
theorem nucleon_content_perLightD :
    (proposed neutron).content - (proposed proton).content =
      contentPerExtraLightD Composite.neutron := by
  have h := nucleon_content.1
  rw [contentPerExtraLightD_active (Or.inl neutron_closes)] at h
  have hd : (lightDown neutron : ℝ) - lightDown proton = 1 := by
    obtain ⟨_, _, _, _, hp, hn, _⟩ := lightDown_catalogue
    rw [hp, hn]; norm_num
  rw [hd, one_mul] at h
  exact h

/-- **Line-bearing support owner.** The kaon's seven line parts have occupancy
`χ + σ = 7` (`StrangeCarrier.kaon_occupancy`); one extra closing orientation carries half. -/
theorem kaon_content_support :
    ((HadronSubstrate.StrangeCarrier.mesonOccupancy 1 : ℕ) : ℝ) / 2 =
      contentPerExtraLightD Composite.kaon0 := by
  rw [HadronSubstrate.StrangeCarrier.kaon_occupancy]
  simp [contentPerExtraLightD, kaon0_open, lineParts_kaon0, sigma_eq, chi_eq]
  norm_num

/-- **Kaon content:** the neutral kaon's remainder is `(σ+χ)/2` per extra light d; the charged
kaon's remainder is zero. Both rows share the binding coupling and charge load. -/
theorem kaon_content :
    (proposed kaon0).content = ((sigma : ℝ) + chi) / 2 ∧
    (proposed kaonPlus).content = 0 := by
  simp [proposed, kaon0_open, kaonPlus_open, lineParts_kaon0, lineParts_kaonPlus,
    charged_switches.2.2.2.2.1, charged_switches.2.2.2.2.2, contentPerExtraLightD]

/-- Both kaon rows share the same binding coupling, and it is the strange-exchange coupling. -/
theorem kaon_binding_coupling :
    (proposed kaon0).bindingCoupling = (proposed kaonPlus).bindingCoupling ∧
    (proposed kaon0).bindingCoupling =
      -(E8Substrate.E8Values.chi : ℝ) *
        (HadronAction.KaonExecution.strangeExchangeBinding).J.re := by
  have hJ := HadronAction.KaonExecution.strangeExchangeBinding_coupling
  constructor
  · simp [proposed, kaon0_open, kaonPlus_open, lineParts_kaon0, lineParts_kaonPlus]
  · rw [hJ]
    simp [proposed, kaon0_open, lineParts_kaon0]

/-- Both kaon rows share the same charge load. -/
theorem kaon_charge_load :
    (proposed kaon0).chargeLoad = (proposed kaonPlus).chargeLoad := by
  simp [proposed, kaon0_open, kaonPlus_open, lineParts_kaon0, lineParts_kaonPlus]

theorem kaon_content_perLightD :
    (proposed kaon0).content - (proposed kaonPlus).content =
      contentPerExtraLightD Composite.kaon0 := by
  rw [kaon_content.1, kaon_content.2, sub_zero]
  simp [contentPerExtraLightD, kaon0_open, lineParts_kaon0]

open ParticleConstants.BoundaryCredits E8Substrate.ProtocolToll in
/-- PM-5's boundary-distributed lift gives one domain per boundary wire for p and one undivided
domain for n. The protocol law alone does not choose the Margin domains. -/
theorem margin_domains :
    (proposed proton).marginDivisor = (boundaryWires.card : ℝ) ∧
    (proposed neutron).marginDivisor = 1 ∧
    protocolCredit (fun _ : Fin positionWires.card => 1) ≠
      -(1 / (proposed neutron).marginDivisor) := by
  rw [identical_channels, coordinate_split_counts.1, coordinate_split_counts.2.1]
  norm_num [proposed, proton_closes, neutron_closes, charged_switches.1,
    charged_switches.2.1, chi_eq, D_eq]

end HadronConstants.CompositeTemplate
