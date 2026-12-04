import PMFermionConstants.Coefficients

/-!
# Premise classes behind the partition coefficients

Each premise behind a `Coefficients.entry` is put in one of four classes.

| Class | Meaning | Action |
| --- | --- | --- |
| `upstream` | Proved elsewhere in the tree. | Cite the theorem. Not a premise of the Tier Ladder. |
| `definition` | A reading of a pillar or rule definition in a PM paper. | Acceptable. Cite file and passage. |
| `mathematics` | Standard mathematics or physics that the tree does not prove. | Acceptable as a named fact. |
| `model` | Not forced by any theorem or PM definition. | Open work. Listed in `workList`. |

The generation count is an upstream input to Subsystem A. KA `GenerationClock` gives the three
generation keys. `silent_tier_square` gives silent-root counts `0, 2, 8 = 2 n^2` at the reordered
keys. That is an observation only. The open item is the map from each generation key to the tier its
records hold (`keyToTier`). The attempted derivations of the count in `RegulationForcing` (termination)
and the deleted `GenerationCount` (git history) are superseded by this upstream input.

The registry records classes and citations. It proves no new physics. A `model` premise stays a named
premise in every theorem that uses it.
-/
namespace PMFermionConstants.CoefficientPremises
open PMElementaryParticles
open Coefficients

inductive PremiseClass | upstream | definition | mathematics | model
 deriving DecidableEq, Repr

structure Premise where
 name : String
 cls : PremiseClass
 citation : String
 deriving Repr

/-- What a `model` premise carries. Leading terms come first in the work list. -/
inductive Weight | leading | correction | tierTwo
 deriving DecidableEq, Repr

open PremiseClass in
/-- Premises behind each coefficient, with their classes. -/
def premisesOf : Kind → List Premise
 | .lineCapacity =>
   [⟨"principal phase per tick", upstream, "PMAction.AlignedRestPhase.line_phase_bound"⟩,
    ⟨"independent additive lines for a sector", model, "SectorCapacity.additive_line_reading (conditional)"⟩]
 | .configuration =>
   [⟨"signature and boundary postulates G, H", definition,
      "PM-1-Arch/paper/5_system1_projection.tex; PMSubstrate.DerivedParameters.one_time, boundary_sphere"⟩,
    ⟨"configDim = (D - q) + 2", upstream, "PMSubstrate.DerivedParameters.configDim; SupportDimension.geometric_values"⟩,
    ⟨"SupportedDisplaceable (first-order displacement)", definition,
      "PM-3-Nested/paper/5_resonant_interface.tex (first-order hop deviation); PMConstants.RegulatoryLabels"⟩,
    ⟨"TierPersistence (restore every admitted displacement)", definition,
      "PMConstants.RegulatoryLabels.restores_iff, missing_label_fails; PM-1 Conservation"⟩,
    ⟨"keyToTier: generation key 2 holds the tier-1 line", model,
      "TierLedger.TierLadder; lead: PMKAutomaton.GenerationClock.silent_tier_square"⟩,
    ⟨"LocalizationByBoundary", model, "Localization"⟩,
    ⟨"ConfigurationImpliesExistence (unit subsumed)", model, "UnitSubsumption"⟩]
 | .colourMultiplier =>
   [⟨"colour record has no owned boundary", model, "Catalogue.IsolatedColourPremise; SupportDimension ownership links"⟩,
    ⟨"own colour cadence (time not subtracted)", model, "RegulationForcing colour configuration"⟩,
    ⟨"colour frame not anchored to the parent", model, "RegulationForcing colour configuration"⟩,
    ⟨"GenerationSharesCone (floor)", model, "Localization; presupposes keyToTier"⟩]
 | .payload =>
   [⟨"D x Delta grid with 172 cells", upstream, "PMSubstrate.E8Values.RM; PMConstants.AvailabilityAudit.uniform_excluded"⟩,
    ⟨"four-row availability mixture", upstream, "PMConstants.AvailabilityAudit.row_excluded"⟩,
    ⟨"one colour reference cell on the grid", model, "ColourRecord reference-cell identification"⟩,
    ⟨"RefreshRetention (exponential survival per refresh)", definition,
      "DecayLaw.ticks_exact; PM-1 survival law; OccupancyCost unit"⟩,
    ⟨"ThreeBodyWeakBound", mathematics, "standard three-body weak rate (MuonRate 192 pi^3 form); BoundaryClosures"⟩]
 | .budget =>
   [⟨"vevRatio", upstream, "PMConstants.ElectroweakE8.vevRatio"⟩,
    ⟨"MassConsistency (one canonical mass)", definition, "OccupancyCost.massEvents; SectorMassReadings.MassConsistency"⟩,
    ⟨"link/event budget calibration", model, "SectorCapacity.LinkBudgetIdentification"⟩,
    ⟨"CouplingReadout y = amplitude", model, "MassInterfaceTransmission.CouplingReadout"⟩,
    ⟨"ReserveMarginIdentification", model, "LeadingSlots.ReserveMarginIdentification"⟩,
    ⟨"TwoBodyWeakWidth", mathematics, "standard two-body weak width; Corrections"⟩]
 | .perLeg =>
   [⟨"reflection ledger (Rule 3)", definition, "PM-3-Nested/paper/2_nested_persistence.tex; PersistenceMechanics.ImpedanceMatching.ledger"⟩,
    ⟨"bounce series L a/(1-a)", upstream, "MassInterfaceCavity.L_leg_series"⟩,
    ⟨"SubstrateLegIdentification (a = causalCoupling)", model, "MassInterfaceCavity.SubstrateLegIdentification"⟩,
    ⟨"carried load is one event", model, "CorrectionsII.toll"⟩]
 | .legs =>
   [⟨"hop = (channel, wire, boundary unit)", definition,
      "PM-3-Nested/paper/5_resonant_interface.tex; PMConstants.RegulatoryLabels.label_count"⟩,
    ⟨"BoundaryStabilizedByInterface (System 5)", definition, "PM-3-Nested/paper/1_introduction.tex System 5"⟩,
    ⟨"hop boundary unit = boundary orientation", definition, "PM-1-Arch/paper/6_system2_impedance.tex Toll note"⟩,
    ⟨"ChannelIsIdentity", model, "Corrections.ChannelIsIdentity"⟩,
    ⟨"CompleteLegActivation", model, "CorrectionsII.CompleteLegActivation"⟩]
 | .holonomy =>
   [⟨"owned spherical boundary", upstream, "PMSubstrate.DerivedParameters.boundary_sphere"⟩,
    ⟨"GaussBonnet", mathematics, "total curvature 2 pi chi of a closed surface"⟩,
    ⟨"SpinHalfHolonomy", mathematics, "spin-1/2 geometric phase = solid angle / 2"⟩,
    ⟨"degree-one cover per refresh", model, "CorrectionsII P3"⟩,
    ⟨"DynamicalPricing", model, "CorrectionsIIProtocol.DynamicalPricing"⟩,
    ⟨"BoundaryHolonomyOwnsPath (P1 subsumed)", model, "BoundaryInterface"⟩]
 | .boundaryCredit =>
   [⟨"configuration chart (2 boundary-point coordinates)", upstream, "PMSubstrate.DerivedParameters.configDim"⟩,
    ⟨"parent maintains the boundary reference", upstream, "PMSubstrate.mapTerm"⟩,
    ⟨"shared once, not per tier", upstream, "SectorMap.shared_once; SectorMap.rule1_no_double_payment"⟩,
    ⟨"unit event price", definition, "OccupancyCost.cost_oneEvent"⟩,
    ⟨"BoundaryReferenceShared", model, "BoundaryCredits.BoundaryReferenceShared"⟩]
 | .margin =>
   [⟨"persistence iff W/k <= R", upstream, "PersistenceMechanics.MinimumMargin.persistent_iff"⟩,
    ⟨"refresh length Delta", definition, "SectorMargin.RefreshTickIdentification; OccupancyCost unit"⟩,
    ⟨"ElectronIsMarginFloor", definition, "PM-3-Nested/paper/3_physics_validation.tex, Note on Absolute Scale"⟩,
    ⟨"MarginQuantum (W = 1 event)", model, "CorrectionsIIMargin.MarginQuantum"⟩,
    ⟨"MarginRadius (R = held provision)", model, "CorrectionsIIMargin.MarginRadius"⟩,
    ⟨"vacuum Margin price", model, "SectorMargin.VacuumMarginPriceIdentification"⟩]
 | .governor =>
   [⟨"restriction keeps a subset", upstream, "PMSubstrate.PersistencePremises.restriction_lowers"⟩,
    ⟨"removed transition lowers the count by its price", definition, "PM-1-Arch/paper/6_system2_impedance.tex, signs"⟩,
    ⟨"MinimalRegulation (provision is the required set)", model, "BoundaryClosures.MinimalRegulation"⟩]
 | .tierTwoArea =>
   [⟨"NerveReading", model, "SliceBoundary"⟩,
    ⟨"NoSelfRegulation", definition, "PM-1 Causality, no self-aliasing (R_M - sigma residual)"⟩,
    ⟨"complete nonself comparisons", model, "TierTwoRegulation.complete_comparison_count"⟩,
    ⟨"endpoint disturbance and readout model", model, "TierTwoRegulation R1"⟩,
    ⟨"ZeroNetNotPriced", model, "deleted GenerationCount (git history)"⟩]
 | .tierTwoLine =>
   [⟨"occupied nested line", model, "TierTwoRegulation"⟩,
    ⟨"midpoint coordinate subsumption and its price", model, "TierTwoRegulation.line_formula"⟩]

/-- Every coefficient has at least one classified premise. -/
theorem premises_nonempty (k : Kind) : premisesOf k ≠ [] := by
 cases k <;> simp [premisesOf]

/-- The `model` premises of a coefficient. -/
def modelPremises (k : Kind) : List Premise :=
 (premisesOf k).filter (fun p => decide (p.cls = PremiseClass.model))

/-- What each coefficient carries. -/
def weight : Kind → Weight
 | .configuration | .colourMultiplier | .payload | .budget => .leading
 | .tierTwoArea | .tierTwoLine => .tierTwo
 | _ => .correction

/-- Order for open work: leading terms, then corrections, then tier two. -/
def workOrder : List Kind :=
 [.configuration, .colourMultiplier, .payload, .budget,
  .lineCapacity, .legs, .perLeg, .holonomy, .boundaryCredit, .margin, .governor,
  .tierTwoArea, .tierTwoLine]

theorem workOrder_complete (k : Kind) : k ∈ workOrder := by
 cases k <;> simp [workOrder]

/-- The ordered list of open `model` premises. -/
def workList : List (Kind × Premise) :=
 workOrder.flatMap (fun k => (modelPremises k).map (fun p => (k, p)))

end PMFermionConstants.CoefficientPremises
