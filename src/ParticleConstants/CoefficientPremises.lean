import ParticleConstants.Coefficients
/-!
# Premise classes behind the partition coefficients

Each premise behind a `Coefficients.entry` is put in one of four classes.

| Class | Meaning | Action |
| --- | --- | --- |
| `upstream` | Proved elsewhere in the tree. | Cite the theorem. Not a premise of the Tier Ladder. |
| `definition` | A reading of a pillar or rule definition in a PM paper. | Acceptable. Cite file and passage. |
| `mathematics` | Standard mathematics that the tree does not prove. Physics laws do not qualify. | Acceptable as a named fact. |
| `model` | Not forced by any theorem or PM definition. | Open work. Listed in `workList`. |

A Standard Model formula is never `mathematics`: the substrate is compared with physics, not built
from it. Such a premise is `model` until its E8 counterpart is derived.

The generation count is an upstream input to Subsystem A (ParticleSubstrate `GenerationClock`). Which tier each
generation holds follows from its mass link (`ParticleAction.MassHop.closing_pattern`, `ladder_order`,
`declared_tier_sets`).

The registry records classes and citations. It proves no new physics. A `model` premise stays a named
premise in every theorem that uses it.
-/
namespace ParticleConstants.CoefficientPremises
open ParticleAction
open Coefficients

inductive PremiseClass | upstream | definition | mathematics | model
 deriving DecidableEq, Repr

structure Premise where
 name : String
 cls : PremiseClass
 citation : String
 deriving Repr

/-- What a `model` premise carries. Leading terms come first in the work list. -/
inductive Weight | leading | correction
 deriving DecidableEq, Repr

open PremiseClass in
/-- Premises behind each coefficient, with their classes. -/
def premisesOf : Kind → List Premise
 | .lineCapacity =>
   [⟨"principal phase per tick", upstream, "E8Action.AlignedRestPhase.line_phase_bound"⟩,
    ⟨"independent additive lines for a sector", definition,
      "PM-3-Nested/paper/2_nested_persistence.tex Capacity Partitioning and Recursive Universality (a sector is a subsystem with a feasible allocation); SectorCapacity.additive_line_reading proves the additive budget from RefreshAllocation alone"⟩]
 | .configuration =>
   [⟨"signature and boundary postulates G, H", definition,
      "PM-1-Arch/paper/5_system1_projection.tex; E8Substrate.DerivedParameters.one_time, boundary_sphere"⟩,
    ⟨"configDim = (D - q) + 2", upstream, "E8Substrate.DerivedParameters.configDim; SupportDimension.geometric_values"⟩,
    ⟨"SupportedDisplaceable (first-order displacement)", definition,
      "PM-3-Nested/paper/5_resonant_interface.tex (first-order hop deviation); E8Constants.RegulatoryLabels"⟩,
    ⟨"TierPersistence (restore every admitted displacement)", definition,
      "E8Constants.RegulatoryLabels.restores_iff, missing_label_fails; PM-1 Conservation"⟩,
    ⟨"SupportTyping: boundary support is 2-dimensional", upstream, "E8Substrate.DerivedParameters.boundary_sphere (S^2)"⟩,
    ⟨"SupportTyping: count/channel 0 (a finite label takes no region)", mathematics,
      "a finite set has dimension 0; SupportDimension.support_typing_of_counts"⟩,
    ⟨"SupportTyping: configuration 1 (sigma coordinates span configDim D 1 = sigma)", upstream,
      "SupportDimension.support_typing_of_counts from family_counts and E8Substrate.DerivedParameters.configDim (a sum of single dimensions)"⟩,
    ⟨"SupportRule (coordinate dimension <= held dimension; boundary needs a closed surface)", mathematics,
      "SupportDimension.SupportRule; a d-dimensional coordinate needs a region of dimension >= d"⟩,
    ⟨"MinimalHeld (a tier holds no more dimension than it must support)", definition,
      "Economy: positive extra cost lowers survival (E8Action.PersistenceSelection.survival_strictAnti)"⟩,
    ⟨"ConeDimensionIdentification: tier n holds an n-dimensional region", upstream,
      "SupportDimension.held_is_support_dimension, given that tier n regulates a coordinate of support dimension n (keyToTier below)"⟩,
    ⟨"keyToTier for leptons and quarks: tier per generation from the mass-link closing pattern", upstream,
      "ParticleAction.MassHop.closing_pattern, ParticleAction.MassHop.ladder_order, ParticleAction.MassHop.lepton_pattern, ParticleAction.MassHop.down_pattern, ParticleAction.MassHop.up_pattern, ParticleConstants.MassHop.tierOf, ParticleConstants.MassHop.refresh_pricing with PersistenceMechanics.BranchPricing.least_cost (per-tick firing: E8Action.MassCurrency.energy_events); quark links fixed by EPLabelGen.links_follow_sector_links"⟩,
    ⟨"drop priced once, carry priced per tick in flight", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex: each term is an expected count per cycle; Toll counts only transitions that return the configuration"⟩,
    ⟨"held region covers every admitted history (a long branch may occur at any tick)", definition,
      "PersistenceMechanics.MinimumMargin.Persistent quantifies over every admitted disturbance sequence"⟩,
    ⟨"a record at rest occupies a pure time step (no spatial part)", definition,
      "rest means no spatial motion; ParticleAction.MassHop.isTimeStep"⟩,
    ⟨"rest packet kept", upstream,
      "ParticleAction.MassHop.time_steps_first_generation (time steps exist only at the first generation), ParticleAction.MassHop.rest_on_time_steps, PersistenceMechanics.BranchPricing.rest_strictly_cheapest"⟩,
    ⟨"mass interface reads a record by family and held level; Reversible Encoding makes it injective", definition,
      "PM-3-Nested/paper/2_nested_persistence.tex Reversible Encoding (PersistenceMechanics.ReversibleEncoding.encode_injective_iff); ParticleConstants.MassHop.distinct_levels"⟩,
    ⟨"family ladder: least strictly increasing levels above the tier floors (up quarks 0, 2, then budget)", upstream,
      "ParticleConstants.MassHop.distinct_levels, ParticleConstants.MassHop.ladder_admissible, ParticleConstants.MassHop.ladder_least, ParticleConstants.MassHop.declared_tier_sets; order from ParticleAction.MassHop.ladder_order and BranchPricing.least_cost"⟩,
    ⟨"LocalizationByBoundary, owned boundary: the support-dimensional cone", upstream,
      "Localization.localized_of_support_and_economy (admission, SupportRule, MinimalHeld)"⟩,
    ⟨"LocalizationByBoundary, no owned boundary: the whole held cone (colour only)", upstream, "ColourLocalization.colour_localization (Gauss on the D4 shells: every site lies in an admissible field; the field's position is not held, PersistenceMechanics.StateIdentity, ParticleSubstrate ColourMap)"⟩,
    ⟨"ConfigurationImpliesExistence (unit subsumed)", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Toll: a transition preserves the defect when its configuration returns to the reference (PersistenceMechanics.StateIdentity.validReturns, involution_orbit_card); Economy: coordinates suffice (RegulatoryLabels)"⟩]
 | .colourMultiplier =>
   [⟨"ColourConfigurationIdentification (count = configDim - 2, plus 2 if owned boundary)", definition,
      "configDim = (D - q) + 2 with the +2 the two boundary-point coordinates (E8Substrate.DerivedParameters.configDim, boundary_sphere); no owned boundary, no +2"⟩,
    ⟨"colour record has no owned boundary", upstream, "ParticleAction ColourConfinement.coloured_support_unbounded (flux on every D4 shell; PM-5: an owned boundary closes the record's support), isolated_colour_records"⟩,
    ⟨"own colour cadence", upstream,
      "RegulationForcing.colour_cadence_not_parent: the parent clock reads the colours apart (clock_reads_colours_apart) and colour is unbroken (E8Constants.ReferenceStabilizer.colour_unbroken)"⟩,
    ⟨"colour record reading is colour-symmetric", upstream, "E8Constants.ReferenceStabilizer.colour_unbroken"⟩,
    ⟨"TimeSubtractionByParent (subtract time iff the parent maintains it)", definition,
      "PM-3 Capacity Partitioning, no double payment: SectorMap.shared_once, rule1_no_double_payment"⟩,
    ⟨"zero time subtraction for the colour configuration", upstream,
      "RegulationForcing.colour_zero_subtraction (own cadence alone is not enough: own_cadence_not_zero_subtraction)"⟩,
    ⟨"colour frame not anchored to the parent", upstream,
      "the parent's reference has no colour response (E8Constants.ReferenceStabilizer.colour_unbroken, ReferenceEconomy.economy_selects_lepton), and its clock is unusable by a colour record (RegulationForcing.colour_cadence_not_parent)"⟩]
 | .payload =>
   [⟨"D x Delta grid with 172 cells", upstream, "E8Substrate.E8Values.RM; E8Constants.AvailabilityAudit.uniform_excluded"⟩,
    ⟨"four-row availability mixture", upstream, "E8Constants.AvailabilityAudit.row_excluded"⟩,
    ⟨"at least one reference value (relative encoding)", upstream,
      "PersistenceMechanics.ReversibleEncoding.differences_without_reference_not_injective"⟩,
    ⟨"exactly one reference value (Economy)", definition,
      "PM-3 Economy; E8Constants.PersistenceClosures.repeat_lowers_margin"⟩,
    ⟨"reference is in-band (stored in the record's own grid)", upstream,
      "no parent supplies the colour frame (UnanchoredColourFrame, upstream above), so the record stores it"⟩,
    ⟨"one reference value occupies one grid cell", upstream,
      "ColourRecord.reference_cell_selected (Economy: maximal payload, as for eta upstream in E8Constants.ReferenceFrames.optimal_172_overhead)"⟩,
    ⟨"finite retention is a weight (exponential survival per refresh)", definition,
      "DecayLaw.ticks_exact; PM-1 survival law; OccupancyCost unit"⟩]
 | .budget =>
   [⟨"vevRatio", upstream, "E8Constants.ElectroweakE8.vevRatio"⟩,
    ⟨"MassConsistency (one canonical mass)", definition, "OccupancyCost.massEvents; SectorMassReadings.MassConsistency"⟩,
    ⟨"link budget in events = vevRatio / sqrt 2", definition,
      "PM-3-Nested/paper/0_abstract.tex m = y v / sqrt 2; E8Constants.ElectroweakE8.vev (vevRatio * me); OccupancyCost.cost_oneEvent (one event = m_e)"⟩,
    ⟨"transmitted field carries the power fraction T", definition,
      "PM-3-Nested/paper/2_nested_persistence.tex Rule 3 ledger (Pr^2 + PT = P)"⟩,
    ⟨"y is the amplitude factor of the coupling", definition, "PM-3-Nested/paper/0_abstract.tex m = y v / sqrt 2 (linear in y)"⟩,
    ⟨"CouplingReadout y = amplitude", upstream,
      "MassInterface.coupling_from_response, from E8Action.RestorationResponse.response_smul"⟩,
    ⟨"t row reserve: the unfired colour-read cells reflect (3/172)", upstream,
      "TopReserve.top_reflects_three (even load, Toll's events, Rule 3 ledger); TopReading.top_unread"⟩]
 | .perLeg =>
   [⟨"reflection ledger (Rule 3)", definition, "PM-3-Nested/paper/2_nested_persistence.tex; PersistenceMechanics.ImpedanceMatching.ledger"⟩,
    ⟨"bounce series L a/(1-a)", upstream, "MassInterfaceCavity.L_leg_series"⟩,
    ⟨"SubstrateLegIdentification (a = causalCoupling)", definition,
      "PM-2-Action/paper/4_appendix_impedance_power_transfer.tex: coupling-event probability scales as 1/Z_vac = alpha; PM-1 Closure c0 = 1 fixes the constant"⟩,
    ⟨"carried load is one event", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex: each term is an expected count weighted by one toll c0, Closure c0 = 1; OccupancyCost.cost_oneEvent"⟩]
 | .legs =>
   [⟨"hop = (channel, wire, boundary unit)", definition,
      "PM-3-Nested/paper/5_resonant_interface.tex; E8Constants.RegulatoryLabels.label_count"⟩,
    ⟨"BoundaryStabilizedByInterface (System 5)", definition, "PM-3-Nested/paper/1_introduction.tex System 5"⟩,
    ⟨"hop boundary unit = boundary orientation", definition, "PM-1-Arch/paper/6_system2_impedance.tex Toll note"⟩,
    ⟨"ChannelIsIdentity", definition,
      "ParticleAction catalogue: matter records are channels (Catalogue.channelLabels; representation premise in SCOPE)"⟩,
    ⟨"every support coordinate is restored", definition, "TierPersistence; PM-1 Conservation"⟩,
    ⟨"LegActivation (a leg exists only to restore)", definition,
      "Economy: positive extra cost lowers survival (E8Action.PersistenceSelection.survival_strictAnti)"⟩,
    ⟨"RestorationByLeg (interface restoration is reflection)", definition,
      "PM-3-Nested/paper/1_introduction.tex System 5 with Rule 3; CorrectionsII.RestorationByLeg. CompleteLegActivation is now CorrectionsII.complete_of_persistence"⟩]
 | .holonomy =>
   [⟨"owned spherical boundary", upstream, "E8Substrate.DerivedParameters.boundary_sphere"⟩,
    ⟨"GaussBonnet", mathematics, "total curvature 2 pi chi of a closed surface"⟩,
    ⟨"SpinHalfHolonomy", mathematics, "the half-angle phase of the spin-1/2 representation over a sphere; applies because ParticleAction certifies half-integral central-rotation parity (CatalogueSpin)"⟩,
    ⟨"DegreeOneBoundaryCovering (one closure per refresh)", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Map: chi full turns to close, one transition per closure (descartes, sphere_two_turns); CorrectionsII.DegreeOneBoundaryCovering"⟩,
    ⟨"DynamicalPricing", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex signs: Protocol merges equivalent attempts and creates none, so its saving is the merged structural part of the uncoordinated baseline (E8Substrate.PersistenceCounts.merging_lowers; LedgerSigns)"⟩,
    ⟨"covering phase saved only along a closing branch (mu yes, tau none)", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Toll: a branch that does not return the configuration within its phase is not a valid transition (PersistenceMechanics.BranchPricing); ParticleConstants.MassHop.loop_within_refresh, ParticleAction.MassHop.long_round_trips"⟩,
    ⟨"BoundaryHolonomyOwnsPath (P1 subsumed)", definition,
      "PM-5-Decay/paper/6_protocol_ledger.tex Protocol 1: boundary-coupled protocols route 100% of their flux through the chi = 2 boundary, so a lepton's owned boundary is the ring it runs on; the muon pays one 'double-cover spin phase lag (2pi)'. Proved from that reading: BoundaryInterface.wall_double_cover, refresh_is_orientation_reversal, streams_price, path_is_one_stream"⟩]
 | .boundaryCredit =>
   [⟨"configuration chart (2 boundary-point coordinates)", upstream, "E8Substrate.DerivedParameters.configDim"⟩,
    ⟨"parent maintains the boundary reference", upstream, "E8Substrate.mapTerm"⟩,
    ⟨"shared once, not per tier", upstream, "SectorMap.shared_once; SectorMap.rule1_no_double_payment"⟩,
    ⟨"unit event price", definition, "OccupancyCost.cost_oneEvent"⟩,
    ⟨"reference required exactly when its coordinate is restored", definition,
      "Rule 2: a restored relative coordinate needs its reference value (ReversibleEncoding.differences_without_reference_not_injective); Economy: none otherwise"⟩,
    ⟨"BoundaryReferenceShared", upstream,
      "assembled from the configuration chart, parent maintenance and sharing (above) and the requirement reading; the chart choice does not reach the credit (BoundaryCredits.credit_independent_of_chart)"⟩]
 | .margin =>
   [⟨"persistence iff W/k <= R", upstream, "PersistenceMechanics.MinimumMargin.persistent_iff"⟩,
    ⟨"refresh length Delta", definition, "SectorMargin.RefreshTickIdentification; OccupancyCost unit"⟩,
    ⟨"ElectronIsMarginFloor", definition, "PM-3-Nested/paper/3_physics_validation.tex, Note on Absolute Scale"⟩,
    ⟨"MarginQuantum (W = 1 event)", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Margin: the resolution floor is one configuration; OccupancyCost.cost_oneEvent"⟩,
    ⟨"radius within held provision (R <= provision)", definition,
      "PM-1 Capacity: a record regulates only with what it holds"⟩,
    ⟨"MarginRadius (R = held provision)", upstream,
      "CorrectionsII.margin_radius_selected with the Selection Principle (survival_strictAnti)"⟩,
    ⟨"vacuum Margin price", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Margin is stated for a localized defect; a record is one (SectorMargin.VacuumMarginPriceIdentification)"⟩]
 | .governor =>
   [⟨"restriction keeps a subset", upstream, "E8Substrate.PersistenceCounts.restriction_lowers"⟩,
    ⟨"removed transition lowers the count by its price", definition, "PM-1-Arch/paper/6_system2_impedance.tex, signs"⟩,
    ⟨"MinimalRegulation (provision is the required set)", definition,
      "Economy: positive extra cost lowers survival (E8Action.PersistenceSelection.survival_strictAnti); PM-1 Selection Principle"⟩]
 | .carriedArea =>
   [⟨"tier-two link has no closing branch; carried lifetime exactly one refresh", upstream,
      "ParticleAction.MassHop.long_round_trips, ParticleAction.MassHop.third_lifetime_is_refresh, ParticleConstants.MassHop.third_area"⟩,
    ⟨"drop priced once, carry priced per tick in flight", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Toll (PersistenceMechanics.BranchPricing)"⟩,
    ⟨"held region covers every admitted history", definition,
      "PersistenceMechanics.MinimumMargin.Persistent quantifies over every admitted disturbance sequence"⟩,
    ⟨"valid returns agree with the reference on every held reading", upstream,
      "PersistenceMechanics.StateIdentity.validReturns; ParticleConstants.MassHop.held_return_counts"⟩,
    ⟨"what a record holds is what a persisting component re-establishes every refresh", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Toll: a transition preserves the defect when it returns the configuration up to what the defect cannot see (PersistenceMechanics.StateIdentity)"⟩,
    ⟨"hop roots read interaction directions; boundary wires are the time orientations", upstream,
      "ParticleAction.MassHop.direction, ParticleAction.MassHop.charm_link_directions, ParticleAction.MassHop.charm_closing_is_time, ParticleAction.MassHop.third_links_read_no_direction; RowTemplate.boundary_wires_are_time"⟩,
    ⟨"tau's boundary-orientation reversal is invisible", upstream, "E8Substrate.PersistenceCounts.toll_identity"⟩,
    ⟨"a colour record's carried hold contains its cone (Rule 1)", upstream, "RowTemplate.colour_cone_inside_carried"⟩]
 | .carriedSuppression =>
   [⟨"with an owned boundary, each configuration line lies in each boundary area", upstream,
      "Localization.carried_suppression (under LocalizationByBoundary, counted at sigma)"⟩,
    ⟨"self-aliasing onto the record's own configuration coordinate is suppressed by the carried subsystem's Governor", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Governor restricts transitions that threaten viability; Toll filter Causality: no self-aliasing"⟩,
    ⟨"restriction only lowers a count", upstream, "E8Substrate.PersistenceCounts.restriction_lowers"⟩]
 | .returnCoordination =>
   [⟨"each packet's hops form a D-direction frame", upstream, "ParticleAction.MassHop.hop_frame"⟩,
    ⟨"same-tick returns are one event; a return at the refresh is the refresh event", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex Protocol merges equivalent attempts (PersistenceMechanics.ReturnCoordination)"⟩,
    ⟨"Economy keeps the packets with the fewest remaining events", upstream,
      "PersistenceMechanics.ReturnCoordination.fewest_events; ParticleConstants.MassHop.third_return_coordination, ParticleConstants.MassHop.third_quark_coordination"⟩,
    ⟨"every c packet saves D - 1", upstream, "ParticleConstants.MassHop.charm_return_coordination"⟩]
 | .carriedLegs =>
   [⟨"a carried branch is an open hop at the interface", definition,
      "PM-3-Nested/paper/1_introduction.tex System 5 with Rule 3: interface restoration is reflection (CorrectionsII.RestorationByLeg); a branch that has not returned is still reflecting"⟩,
    ⟨"Delta branches open at once (one per tick, lifetime Delta)", upstream,
      "ParticleAction.MassHop.third_lifetime_is_refresh; PersistenceMechanics.BranchPricing"⟩,
    ⟨"bounce series a/(1-a) per open leg", upstream, "MassInterfaceCavity.per_leg_series"⟩,
    ⟨"SubstrateLegIdentification (a = causalCoupling)", definition,
      "PM-2-Action/paper/4_appendix_impedance_power_transfer.tex: coupling-event probability scales as 1/Z_vac = alpha; PM-1 Closure c0 = 1 fixes the constant"⟩,
    ⟨"carried load is one event", definition,
      "PM-1-Arch/paper/6_system2_impedance.tex: each term is an expected count weighted by one toll c0, Closure c0 = 1; OccupancyCost.cost_oneEvent"⟩]

/-- Every coefficient has at least one classified premise. -/
theorem premises_nonempty (k : Kind) : premisesOf k ≠ [] := by
 cases k <;> simp [premisesOf]

/-- The `model` premises of a coefficient. -/
def modelPremises (k : Kind) : List Premise :=
 (premisesOf k).filter (fun p => decide (p.cls = PremiseClass.model))

/-- What each coefficient carries. -/
def weight : Kind → Weight
 | .configuration | .colourMultiplier | .payload | .budget | .carriedArea | .carriedSuppression => .leading
 | _ => .correction

/-- Order for open work: leading terms, then corrections. -/
def workOrder : List Kind :=
 [.configuration, .colourMultiplier, .payload, .budget, .carriedArea, .carriedSuppression,
  .lineCapacity, .returnCoordination, .legs, .perLeg, .carriedLegs, .holonomy, .boundaryCredit, .margin, .governor]

theorem workOrder_complete (k : Kind) : k ∈ workOrder := by
 cases k <;> simp [workOrder]

/-- The ordered list of open `model` premises. -/
def workList : List (Kind × Premise) :=
 workOrder.flatMap (fun k => (modelPremises k).map (fun p => (k, p)))

end ParticleConstants.CoefficientPremises
