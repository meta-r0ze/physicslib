import ParticleConstants.TierTwoGap
import ParticleConstants.BoundaryClosures
/-!
# Canonical partition-coefficient references (no new mass values)

The registry points to upstream quantities rather than creating another set
of scalar definitions. Its radius argument belongs only to the existing
record Margin law. Proven identities and physical application status are
separate: a number/series identity is not a sector execution mechanism.
A record-owned entry has one supplied owner, not three simultaneous charges.
The boundary credit is booked in C, not A; its upstream price is unchanged. It is a
Rule-1 credit, not a negative Map term: the parent's Map maintains the two boundary
references, so the record does not provision them a second time (`SectorMap.shared_once`).
PM-1's sign rule (Capacity, Margin, Map and Toll add; Governor and Protocol subtract) holds.
No registry entry is exported through Values, and no versioned model is edited.
Record-dependent entries (`carriedArea`, `returnCoordination`) give tau's value as the reading and
name the other records' values in `source`; the rows take them from `RowTemplate.Switches`.
-/
noncomputable section
namespace ParticleConstants.Coefficients
open ParticleAction
open E8Substrate E8Substrate.E8Values SectorCurrency CorrectionsII BoundaryCredits

inductive Kind
 | lineCapacity | configuration | colourMultiplier | payload | budget
 | perLeg | legs | holonomy | boundaryCredit | margin | governor
 | carriedArea | carriedSuppression | returnCoordination | carriedLegs
 deriving DecidableEq, Repr
inductive Status | proved | namedPremise | open | underived deriving DecidableEq, Repr
inductive Owner | fixed (subsystem : Subsystem) | record deriving DecidableEq

structure Entry where
 owner : Owner
 pillar : Pillar
 reading : ℝ → ℝ
 source : String
 derivingTheorem : String
 premises : List String
 status : Status

/-- The orientation readout: a bijection from the boundary's two orientations to the wall walk's
direction labels that carries orientation reversal to the native refresh. A bijection alone does not
identify native geometry; the second clause is the native part. -/
def HopBoundaryOrientationIdentification (readout : Fin 2 → Bool) : Prop :=
 Function.Bijective readout ∧
 ∀ (i : Fin 2) (p : ParticleSubstrate.WallRestPhase.Ports), p.2 = readout i →
   ((ParticleSubstrate.WallRestPhase.step (ParticleSubstrate.RestWorkload.arcMarkers 43))^[43] p).2 =
     readout (Fin.rev i)

/-- **The native orientation readout.** The walk's direction label reads the orientation, and one
refresh reverses it (`ParticleSubstrate.WallRestPhase.refresh_reverses`). -/
theorem hop_orientation_native : HopBoundaryOrientationIdentification (fun i => decide (i = 1)) := by
 refine ⟨by decide, fun i p hp => ?_⟩
 rw [ParticleSubstrate.WallRestPhase.refresh_reverses, hp]
 fin_cases i <;> decide

/-- One entry per coefficient. `record` means an explicit once-only physical
owner is required; it does not instantiate a price in all A/B/C slots. -/
def entry : Kind → Entry
 | .lineCapacity => ⟨.fixed .A,.capacity,fun _ => capacityTerm baseline,
   "E8Substrate.capacityTerm baseline", "AlignedRestPhase.line_phase_bound; WallRestPhase.capacity_comparison",
   ["principal phase; independent additive lines for a sector"],.proved⟩
 | .configuration => ⟨.fixed .A,.capacity,fun _ => sigma,
   "E8Substrate.E8Values.sigma", "SupportDimension.geometric_values; RegulationForcing.lepton_row",
   ["signature/boundary postulates; occupied held line; displacement/restoration/localization"],.namedPremise⟩
 | .colourMultiplier => ⟨.fixed .A,.capacity,fun _ => D,
   "E8Substrate.E8Values.D", "RegulationForcing.colour_configuration_D; colour_total_count",
   ["B supplies the frame: own cadence, no boundary, zero time subtraction, all-axis displacement"],.namedPremise⟩
 | .payload => ⟨.fixed .B,.map,fun _ => overhead,
   "E8Substrate.E8Values.overhead", "ColourRecord.payload_fraction; ColourRecord.four_row_mixture; SectorCurrency.retained_payload_full",
   ["reference-cell/grid/measure/word admission; finite retention is a weight, not exactly one"],.namedPremise⟩
 | .budget => ⟨.fixed .C,.capacity,fun _ => LinkBudget.linkBudget,
   "LinkBudget.linkBudget (abbrev ElectroweakE8.vevRatio causalCoupling / sqrt 2)",
   "TopReserve.top, top_value (t row: budget times 13/sqrt 172)",
   ["link/event budget calibration; mass/coupling readout"],.namedPremise⟩
 | .perLeg => ⟨.fixed .C,.toll,fun _ => toll 1 causalCoupling,
   "CorrectionsII.toll 1 E8Substrate.causalCoupling", "MassInterface.per_leg_series; CorrectionsII.toll_formula",
   ["SubstrateLegIdentification; carried load; reflection/return law and event price"],.namedPremise⟩
 | .legs => ⟨.fixed .C,.toll,fun _ => Corrections.couplingLabels.card,
   "Corrections.couplingLabels.card", "Corrections.coupling_label_count; BoundaryInterface.admitted_leg_count",
   ["ChannelIsIdentity full template; interface execution; CompleteLegActivation; hop boundary orientation reading"],.namedPremise⟩
 | .holonomy => ⟨.fixed .C,.protocol,fun _ => BoundaryInterface.boundaryProtocol true 1,
   "BoundaryInterface.boundaryProtocol true 1", "CorrectionsII.spherical_phase; BoundaryInterface.holonomy_reading",
   ["owned spherical boundary; GaussBonnet; degree-one cover; SpinHalfHolonomy; refresh/pricing; BoundaryHolonomyOwnsPath"],.namedPremise⟩
 | .boundaryCredit => ⟨.fixed .C,.map,fun _ => referenceCost.value (Finset.univ : Finset Reference),
   "BoundaryCredits.referenceCost.value univ", "BoundaryCredits.shared_credit; parent_price",
   ["BoundaryReferenceShared; configuration chart; maintained parent; unit price; once-only funding"],.namedPremise⟩
 | .margin => ⟨.record,.margin,margin,
   "CorrectionsII.margin", "SectorMargin.cheapest_record; CorrectionsII.margin_reading; margin_formula",
   ["one correction owner; disturbance/radius/clock/price; MarginQuantum/Radius; electron floor already included"],.namedPremise⟩
 | .governor => ⟨.record,.governor,fun _ => (governorEntry 0 le_rfl).events.net,
   "BoundaryClosures.governor_zero (minimal-removal price reading)", "BoundaryClosures.required_restriction_is_identity; governor_zero",
   ["MinimalRegulation; viable restriction; removal-price scope; not a proof of B colour isolation or controller cost"],.namedPremise⟩
 | .carriedArea => ⟨.fixed .C,.capacity,fun _ => chi,
   "valid returns times Delta^2 (carried lifetime one refresh): tau chi, b sigma, c 1",
   "ParticleConstants.MassHop.third_area; ParticleAction.MassHop.third_lifetime_is_refresh; ParticleConstants.MassHop.held_return_counts; RowTemplate.colour_cone_inside_carried",
   ["carried branches; held region covers every history; valid returns agree on every held reading (state identity)"],.namedPremise⟩
 | .carriedSuppression => ⟨.fixed .C,.governor,fun _ => sigma,
   "E8Substrate.E8Values.sigma per line event per boundary coordinate",
   "Localization.carried_suppression; RowTemplate.row_tau",
   ["owned boundary; LocalizationByBoundary; self-aliasing onto the record's own configuration coordinate is suppressed"],.namedPremise⟩
 | .returnCoordination => ⟨.fixed .C,.protocol,fun _ => D,
   "coordinated returns per packet: D for tau and b, D - 1 for c (RowTemplate.Switches.saving)",
   "ParticleAction.MassHop.hop_frame; ParticleConstants.MassHop.third_return_coordination; ParticleConstants.MassHop.third_quark_coordination; ParticleConstants.MassHop.charm_return_coordination; PersistenceMechanics.ReturnCoordination",
   ["same-tick returns are one event; a return at the refresh is the refresh; Economy keeps the fewest-event packets"],.namedPremise⟩
 | .carriedLegs => ⟨.fixed .C,.toll,fun _ => toll Delta causalCoupling,
   "CorrectionsII.toll Delta E8Substrate.causalCoupling (Delta open carried branches)",
   "MassInterface.per_leg_series; ParticleAction.MassHop.third_lifetime_is_refresh; RowTemplate.row",
   ["a carried branch is an open hop; one per tick, lifetime Delta; SubstrateLegIdentification; carried load is one event"],.namedPremise⟩

theorem capacity_reference (R : ℝ) : (entry .lineCapacity).reading R=Real.pi*(Delta:ℝ) := rfl

theorem per_leg_reference (R : ℝ) :
 (entry .perLeg).reading R=causalCoupling/(1-causalCoupling) := by
 simp [entry,toll_formula]

theorem credit_reference (R : ℝ) : (entry .boundaryCredit).reading R=mapTerm baseline := parent_price

theorem margin_reference (R : ℝ) :
 (entry .margin).reading R=(Delta:ℝ)*marginTerm baseline/R := margin_formula R

theorem governor_price_reference (R : ℝ) : (entry .governor).reading R=0 := by
 simp [entry,governorEntry,SourcedEntry.events,Entry.net,EventSource.events]

theorem governor_minimality {Op : Type*} [DecidableEq Op] {required provision : Finset Op}
 (hm : BoundaryClosures.MinimalRegulation required provision) (keep : Op → Prop) [DecidablePred keep]
 (viable : required⊆provision.filter keep) (unitPrice R : ℝ) :
 unitPrice*((provision\provision.filter keep).card:ℝ)=(entry .governor).reading R := by
 rw [governor_price_reference]
 exact BoundaryClosures.governor_zero hm keep viable unitPrice

/-- The typed bookkeeping route; the credit's amount is the original one. -/
abbrev bookBoundaryMap := BoundaryCredits.fillMap .C

theorem map_booked_C (required parent : Finset Reference)
 (other : Subsystem → Pillar → SourcedEntry) :
 (bookBoundaryMap required parent other .C .map).events.net= -credit required parent :=
 filled_map .C required parent other

theorem owner_change_preserves_credit (owner : Subsystem) (required parent : Finset Reference)
 (other : Subsystem → Pillar → SourcedEntry) :
 (fillMap owner required parent other owner .map).events.net=
 (bookBoundaryMap required parent other .C .map).events.net := by
 rw [filled_map,map_booked_C]

/-- Transfer a distinct boundary component, not an extra credit over the
old booking. The untouched background must not already contain this component. -/
theorem map_component_transfer (required parent : Finset Reference)
 (other : Subsystem → Pillar → SourcedEntry)
 (hA : (other .A .map).events.net=0) (hC : (other .C .map).events.net=0) :
 (fillMap .A required parent other .A .map).events.net+
 (fillMap .A required parent other .C .map).events.net=
 (bookBoundaryMap required parent other .A .map).events.net+
 (bookBoundaryMap required parent other .C .map).events.net := by
 have hAC : (fillMap .A required parent other .C .map).events.net=(other .C .map).events.net := by
   simp [fillMap]
 have hCA : (bookBoundaryMap required parent other .A .map).events.net=(other .A .map).events.net := by
   simp [bookBoundaryMap,fillMap]
 rw [filled_map,hAC,hCA,map_booked_C,hA,hC]
 ring

theorem boundary_credit_owner : (entry .boundaryCredit).owner=.fixed .C := rfl

end ParticleConstants.Coefficients
