# Inhabitability audit (2026-12-21)

Lean proves anything from a hypothesis that cannot be inhabited. This audit lists the
premise structures, reading/postulate/identification bundles and global Prop hypotheses used in
`src/` (excluding `src/PersistenceMechanics/Execution/`, under active edit, and treating the
vendored `src/classification/` library as read-only). Counts by class:

| Class | Count | Meaning |
|---|---:|---|
| Contradictory | 4 | fields inconsistent; `IsEmpty`/`False` proved or supplied by the library’s own steps |
| Cheap | 11 | easy instance built near the definition in this commit |
| Inhabited | 25 | constructed instance or existence proof already in the library |
| Unknown | 3 | no instance supplied; what an instance needs is stated |

## Contradictory structures

| Structure | Proof | Theorems depending on it |
|---|---|---|
| `E8Action.CoulombKernel.Kernel` (old delta-source form, deleted) | `isEmpty_delta_kernel`, `not_delta_kernel` (`lap_sum_zero`) | old `pairEnergy`, `pairEnergy_symm`; fixed by replacing with neutral-source `Kernel`, `singleton_kernel` |
| `ParticleAction.ColourConfinement.ColourField m` | `isEmpty_colourField` (disjoint shells, `fluxFloor > 0`, fixed `m.demand`) | `coloured_source_not_persists` (field hypotheses impossible), `isolated_colour` (its `ColourField` hypothesis impossible) | Reading: this emptiness is the confinement result (an isolated coloured source cannot pay for its field); restate the dependent implications directly (ParticleAction TODO).
| `ParticleAction.ColourConfinement.ColouredRecord o m` for non-singlet `o` | `isEmpty_colouredRecord_nonsinglet` via `coloured_gauss` + `isEmpty_colourField` | `coloured_gauss`, `coloured_support_unbounded`, non-singlet branch of `RecordPersists`, `isolated_colour_records`, `persistent_subset_records` | Reading: this emptiness is the confinement result (an isolated coloured source cannot pay for its field); restate the dependent implications directly (ParticleAction TODO).
| `classification.ELEM.AnalyticSetting q` | Intended: uninhabited by design. It is the hypothesis of the class-number-one proof by contradiction (`ELEM.Glue`, "The analytic contradiction": no q ≥ 2^15 with class number one), so its emptiness is the theorem. Not a defect | none |

The two `ParticleAction` structures are recorded in `src/ParticleAction/TODO.md`; do not
redesign them here. The `AnalyticSetting` structure is an intentional contradiction scaffold of
the vendored ELEM proof, not an E8Action/PM hypothesis; its emptiness is the proof by contradiction.

## Cheap instances added

| Candidate | Instance / theorem |
|---|---|
| `E8Substrate.DerivedParameters.BoundaryPostulate` | `boundaryPostulate_sphere` (`S = orientable 0`) |
| `E8Substrate.E8Unique.Hyp` | `hyp_gram` (using `RankEight.e8_even_unimodular`) |
| `ParticleConstants.BoundaryInterface.BoundaryStabilizedByInterface` | `canonicalAccount` (owner `.C`, support `interfaceSupport`) |
| `ParticleConstants.BoundaryCredits.BoundaryReferenceShared` | `boundaryReferenceShared_false` (owner false, no required references) |
| `ParticleConstants.Corrections.ChannelIsIdentity` | `channelIsIdentityWitness` (channel-indexed hop, coupling-label template) |
| `E8Constants.LinkPreparation.QuarkHops` | `quarkHops_transfer_one` (`transfer (fun _ => 1)`) |
| `E8Action.Admission.Admitted` | `admitted_identity` (identity matrix supported on diagonal relation) |
| `PMCosmology.Hypotheses.CosmoModel` | `witness` (`load = 1`, `L = id`, `a = 1`, `w = -4/3`) |
| `PMCosmology.Readout.HomogeneousReadout` | `witness` (`N = V = a = 1`) |
| `ParticleAction.WireSchedule.Premises` | `Premises.witness` (zero-tick, always-admitting Boolean) |
| `ParticleSubstrate.WallRestPhase.StreamBinding` | `StreamBinding.trivial` (empty marker) |

## Inhabited in the library

| Candidate | Witness / existence theorem |
|---|---|
| `E8Substrate.Vacuum.Geometric` | `e8_geometric` |
| `E8Substrate.Vacuum.ClockPostulates` | `e8_clock` |
| `E8Substrate.Vacuum.SectorPostulates` | `e8_sectors` |
| `E8Substrate.Vacuum.Economical` | `e8_economical` |
| `E8Substrate.Vacuum.Substrate` | `e8` |
| `E8Substrate.DerivedParameters.SignaturePostulate` | `signature_witness` |
| `E8Substrate.Impedance.Parameters.Admissible` | `baseline_admissible` |
| `E8Constants.Allocation.Compatible` | `allocation_exists` |
| `E8Constants.TableConsequences.Premises` | `witness` |
| `E8Constants.ResourceSelection.Process` | `witness`, `process_exists` |
| `E8Constants.RepairBudget.ExactRepair` | `witness` |
| `E8Constants.SharedReference.ReferenceLayout` | `witness` |
| `E8Constants.ColourReference.ColourLayout` | `witness` |
| `E8Constants.ControllerLedger` admissibility predicates | `baseline_controller_least`, `target_controller_least`, `allEqual_controller_least` witnesses |
| `E8Action.GeneratorConstraints.Admissible` | `zero_admissible` (for any supplied `Data`) |
| `E8Action.CoulombKernel.Kernel` (neutral-source form) | `kernel_exists` on every nonempty connected substrate, including `singleton_kernel` |
| `E8Action.CoulombKernel.HarmonicKernelConstants` | `harmonicKernelConstants_of_connected`; singleton instance |
| `PersistenceMechanics.UnitaryPillars.UnitaryProtocol` | `openPairBinding` (HadronAction), `movingProtocol` instances |
| `PersistenceMechanics.ReturnCoordination.ReturnBinding` | `RowRecord.tau_return_binding` witness |
| `ParticleSubstrate.Components` family (`Clock`, `NodeRegisters`, `Controller`, `RootPulses`, `Receiver`, `Links`, `Payload`, `Reference`, `Readout`, `Records`, `Boundary`, `Maintenance`, `EPEndpoint`) | explicit constructors `clock`, `nodeRegisters`, `controller`, `rootPulses`, `receiver`, `links`, `payload`, `reference`, `readout`, … (conditional on supplied Prop fields) |
| `ParticleConstants.SectorMap.ReferenceCost` | `Localization.unitEventCost` |
| `E8Action.GeneratorConstraints.Data` | `GeneratorConstraints.singleSite` supports `zero_admissible` |
| `E8Action.AmplitudeTrace.Basis` | `AmplitudeTrace.coordinate_basis` at zero momentum and mass |
| `E8Action.MassGap.SlabGap.Regime` | `SlabGap.point_regime` on one vertex with empty plaquettes |
| `E8Action.MassGap.HessianGap.Region` / `PathSystem` | `HessianGap.directPaths` on any finite set, unit length and congestion |

The four foundation witnesses in `E8Action.FoundationInstances` establish consistency.
They do not certify the intended large lattice or the spectrum at a specific mass.
The remaining three original unknowns are outside the four foundation layers.

## Unknown (no instance supplied)

| Candidate | What an instance needs |
|---|---|
| `ParticleAction.ColourConfinement.RecordPersists` | a persisting model; for non-singlet objects it is contradictory by the `ColouredRecord` field, singlet branch remains conditional on a model |
| `ParticleConstants.SectorCapacity.RefreshAllocation` | a feasible `CapacityPartitioning.Feasible` allocation of the workload in the interface capacity |
| `ParticleSubstrate.ColourMap.ReferenceRecord` / `ColourReadout` | a concrete model/readout with zero correction at the reference signal; no global instance is supplied |

## What changed

- `E8Action.CoulombKernel`: old delta-source form proved empty and deleted; neutral-source kernel,
  normalization and harmonic existence criterion installed.
- `ParticleAction.ColourConfinement`: proved `isEmpty_colourField`,
  `isEmpty_colouredRecord_nonsinglet`; recorded in `ParticleAction/TODO.md`.
- Added the cheap witnesses listed above in their owning modules; no values or definitions were
  changed.
- `PersistenceMechanics/TODO.md` review item points here.

## Uniform allocations and Economy audit (2026-12-21)

This section audits the two review items from `src/E8Substrate/TODO.md`: uniform allocations
(`ClosureSymmetry.invariant_measure_uniform`, `CapacityPartitioning.symmetric_share`, the
`ChannelShares` shares, and similar uniform-share results) and Economy uses (`economy_from_hazard`,
`Economical`, `Clock.least_unique_clock`, and the explicit Economy-selection theorems).
Classes: **proved** means the concrete group/transitivity (or the conditional hazard comparison)
is proved in Lean; **cited reading** means the application carries an unproved symmetry/selection
premise or named reading; **missing** means a uniform share or Economy selection is used without
the transitive group or without the needed hazard composition/comparable-exposure premise.

### Uniform allocations

| # | Use | Group used | Sample | Transitivity check | Class |
|---|---|---|---|---|---|
| U1 | `ClosureSymmetry.invariant_measure_uniform`; `perm_transitive` | full `Equiv.Perm α` | arbitrary finite `α` | `perm_transitive` (swap) | proved |
| U2 | `PersistenceMechanics.ChannelMeasure.probability_perm_uniform` | full `Equiv.Perm ι` | arbitrary finite `ι` | same swap proof | proved |
| U3 | `CapacityPartitioning.symmetric_share` / `symmetric_share_unit`; `perm_transitive` | full `Equiv.Perm (Fin N)` | `Fin N` rows | `perm_transitive` / swap in proof | proved |
| U4 | `ChannelSymmetry.invariant_uniform` / `invariant_constant` | ten explicit generators `reflS`, `hada`, `swapS` | the 32 `channels` | `orbit_all : reach 8 = univ`; invariant functions constant | proved |
| U5 | `PreparationSelection.packet_preparation_uniform`; `ChannelPlacement.packet_preparation_uniform_channelCoord`; `WireReferenceCost.uniform_if_inherited` | same ten channel generators | 32 substrate channels; 16 packet channels via injective `emb` | U4 transitivity proved; conditional on `hP` | proved |
| U6 | `ImpedanceTerms.governor_uniform` / `governor_baseline`; `TollGovernor.governorPerSlot` | cyclic shift `x ↦ x + 1` on `ZMod 43` | `ZMod 43` slots | `shift_transitive` added | proved |
| U7 | `RegulatoryBudget.cyclic_uniform`; `clock_credit`, `directional_credit`; `ResourceSelection.scalar_forced`, `process_compatible` | cyclic `finRotate 43` / `finRotate 4` | `Fin 43` / `Fin 4` | `finRotate_transitive`; existing iterate proof | proved |
| U8 | `AvailabilityAudit.uniform_of_dir_invariant` | generated by `gridTick` and `dirTick` | `Grid = Fin 4 × Fin Δ` (172 cells) | `dir_cycle_transitive` plus tick induction; conditional on `hd` | proved |
| U9 | `SamplingDynamics.full_orbit_frequency` / `uniform_full_cycle_exists` | cyclic `orbitAdvance` | finite `Ω` via `Fin N ≃ Ω` | full enumerated orbit; `actual_tick_enumeration` | proved |
| U10 | `PersistenceMaximin.maximin_iff`, `maximin_product`, `uniform_law` | no group; maximin equalization | arbitrary finite `Ω` | uniform is unique maximin law | proved |
| U11 | `SingletReference.singlet_reference_share` | full `Equiv.Perm (Fin D)` hypothesis | `Fin D` = 4 colour rows | no physical colour-symmetry transitivity proof; only formal `hsym` | cited reading |
| U12 | `NucleonOperations.reference_funding` | full `Equiv.Perm (Fin D)` hypothesis | 4 colour rows | same; no group constructed | cited reading |
| U13 | `NucleonLedger.reference_eq_share` | full `Equiv.Perm (Fin D)` hypothesis | 4 colour rows | same; `hsym` passed through | cited reading |
| U14 | `NucleonBooking.row_from_operations` | via `reference_funding` | 4 colour rows | same; `hs` hypothesis | cited reading |
| U15 | `ChannelShares.unitShare_symmetric` | full `Equiv.Perm (Fin 14)` hypothesis | 14 type-preserving quark channels | no group or transitivity proof for the 14 labels | cited reading |
| U16 | `Content.pion_content` | full `Equiv.Perm (Fin 14)` hypothesis | 14 quark channels | same; `hs` premise | cited reading |
| U17 | `Content.pion_content_flip_coupling` | full `Equiv.Perm (Fin 14)` hypothesis | 14 quark channels | same; `hs` premise | cited reading |
| U18 | `ChannelShares.halfTurnShare_symmetric` | full `Equiv.Perm (Fin 14)` hypothesis | 14 quark channels | same; no physical group | cited reading |
| U19 | `MagneticShare.part_share` | full `Equiv.Perm (Fin 3)` hypothesis | 3 constituent parts | formal full perm; no part-symmetry group proof | cited reading |
| U20 | `WireReferenceCost.uniform_if_maximin` | no group; maximin premise | 16 packet channels | conditional maximin; no transitive group | cited reading |
| U21 | `PreparationSelection.preparation_selected` / `any_family_selects_uniform` | no group; `LawSelection` average-rate selection | 16 packet channels; explicit family | candidate laws supplied; physics hazard model open | cited reading |
| U22 | `SelectedAvailability.selected_mass`, `selected_normalized`, `selected_tick_invariant`, `selected_excluded` | no group; direct `LawSelection.uniform` | 172-cell `Grid` | selection model family/action rate not supplied | cited reading |
| U23 | `PersistenceEvents.corrections_as_probabilities`, `toll_persistence`, `protocol_persistence` | counting `EventCount.prob`; symmetry only cited in doc | residual addresses, clock slots, packet/address samples | arithmetic counts; no group transitive proof attached | cited reading |
| U24 | `PersistenceMaximin.toll_maximin`, `protocol_maximin`, `margin_maximin` | maximin premise | Toll/Protocol/Margin configuration samples | conditional on `Maximin`; no symmetry group | cited reading |
| U25 | `CarrierReadoutOrbits.weights_unique`; `GaugePersistenceChoice`; `SelectedColourLoad.average_minimizer_uniform` / `worst_minimizer_uniform` | no group; cost-minimizer premise | 16 carriers / colour grid | `hopt` minimizer premise; no symmetry group | cited reading |
| U26 | Direct `unitShare` uses in `PionExecution.openPairBinding`/coherence, `PionLink`, `PionMaintenance` | none | abstract 14 quark channels | no transitivity theorem; numeric share used directly | missing |
| U27 | Direct `unitShare` uses in `CompositeTemplate.proposed`, `CompositeMasses`, `MesonLines` pion row | none | abstract 14 quark channels | no transitivity theorem; numeric share used directly | missing |
| U28 | Direct `halfTurnShare` uses in `KaonExecution.strangeExchangeBinding`, `Content` kaon terms, `CompositeTemplate.proposed`, `CompositeMasses` | none | abstract 14 quark channels | no transitivity theorem; numeric share used directly | missing |
| U29 | `Units.inverseD` / `CompositeTemplate.reference` closed-row credit `-1/D` | none | 4 colour rows | value hard-coded; no `hsym` or group proof at use site | missing |
| U30 | `MagneticShare.coreMoment`, `strangeShare`, `lambdaCore`, `omegaCore` hard-coded `M/3` / `1/3` / `/6` | none | three constituent parts | value hard-coded; no `hsym` or part-symmetry proof | missing |
| U31 | `WireReferenceCost.uniform_slot_weights` | none | 16 packet channels | counting `EventCount.prob`; no symmetry/maximin premise | missing |
| U32 | `TollGovernor.emissionBoundary_weight`, `emission_nonaliasing` | none | Toll sample / 172 target addresses | counting fractions; no transitivity proof | missing |

Original counts before the foundation review: **proved 10**, **cited reading 15**, **missing 7**. The physical-symmetry
transitivity missing from the cited-reading rows remains: U11–U19 (colour rows, 14 quark channels,
three parts), U20 (maximin alternative), U21–U22 (selection-model premises), U23–U24 (maximum/
counting premises), U25 (cost-minimizer premise). The `symmetric_share` and
`invariant_measure_uniform` full-permutation proofs are formally complete; what is not proved is
that the actual substrate symmetry group realizes those permutations on the named sample.

Cheap cases proved while auditing: `ClosureSymmetry.perm_transitive`,
`CapacityPartitioning.perm_transitive`, `ImpedanceTerms.shift_transitive`,
`RegulatoryBudget.finRotate_transitive`, and `AvailabilityAudit.dir_cycle_transitive`.
`ChannelSymmetry.orbit_all` already proves transitivity for U4/U5; no value or definition was
changed.

### Economy uses

| # | Use | Candidates / hazard composition | Comparable exposure | Class |
|---|---|---|---|---|
| E1 | `PersistenceMechanics.Selection.selection_principle`; `LawSelection.law_selection`, `selected_uniform_average`, `selected_uniform_worst` | candidate action functions `S i T` supplied; common `β`; composition not required by the theorem | common time `T` and asymptotic rates explicit | proved conditional |
| E2 | `E8Action.PersistenceSelection.most_persistent_iff_cheapest`, `within_family_iff_cheapest` | costs `C` supplied; common `β`; monotone `exp(-β C)` | common cost/exposure `C` in the theorem | proved conditional |
| E3 | `Vacuum.e8_economical_of_hazard` (added) | `F` positive, multiplicative (`hmul`), `F 1 < 1`; per-register composition supplied | same `F` for all geometric ranks | proved conditional |
| E4 | `Clock.least_unique_clock_most_persistent` (added) | per-slot survival `r ^ Δ`, common `0 < r < 1` | one-period exposure `Δ` slots common | proved conditional |
| E5 | `VacuumIndependence.economy_needed` | no hazard comparison; geometric `e8⊕e8` non-economic witness | not applicable | proved counterexample |
| E6 | `ReferenceMaintenanceLedger.alternative_same_total`, `alternative_unreachable` | no hazard; equal additive total cost and equal executable work | same supplied ledger currency | proved counterexample |
| E7 | `Vacuum.economy_from_hazard`; `least_rank_most_persistent` | `hmul`/`hpos`/`h1` and common `F` supplied; no construction of independent geometric registers | same `F` assumed; no candidate exposure proof | cited reading |
| E8 | `Vacuum.Economical`, `e8_economical`, `geometric_selects_e8`, `MainTheorem`, `DerivedParameters`, `RequirementMap` consumers | rank minimization by definition/hypothesis `hmin`; no hazard composition | no hazard/exposure; `MainTheorem` still assumes `hmin` | cited reading |
| E9 | `E8Action.OtherWallStationary.economy_selects` | common `β`, supplied price `p`; no independent hazard composition proof | same price model on all `(δ,v)` options | cited reading |
| E10 | `PreparationSelection.preparation_selected`, `any_family_selects_uniform` | explicit candidate family `{uniform, rescue}` or arbitrary containing uniform; average-rate action supplied | common `T`, `β`; physical hazard identification explicitly open | cited reading |
| E11 | `SectorObligations.persistent_owner` | common `β`, `c0`, `p`; cost linear in sector count; no per-sector hazard composition | same cost unit/card exposure | cited reading |
| E12 | `VevEntry.persistent_one_insertion` | common `β`, `c0`, `p`; insertion cost linear in `a+b`; no doublet-read hazard composition | same insertion price/exposure | cited reading |
| E13 | `ParticleSubstrate.TypedModes.EconomyPerType`, `economy_kernel` | per-type application of `OtherWallStationary.economy_selects`; reference states/prices supplied | per-type model; no joint cross-type exposure/composition | cited reading |
| E14 | `Clock.least_unique_clock` | only `IsLeast` of `{Δ | 32 ≤ Δ ∧ UniqueClock (-Δ)}`; prose "paid tick" cites Economy; no hazard composition | no exposure model; no survival action per period | missing |
| E15 | `ReferenceEconomy.economy_unconstrained`, `economy_selects_lepton` | pure `extraCost` inequalities; no hazard model | common `η` and three-sector count, no survival exposure | missing |
| E16 | `SectorObligations.economy_single_owner`, `economy_single_owner_full` | pure cardinality cost at positive `η`; no hazard composition | no hazard/exposure | missing |
| E17 | `VevEntry.economy_one_insertion` | pure insertion-count cost; no hazard model | no hazard/exposure | missing |
| E18 | `ContentWeight.economy_selects_intensive` | explicitly two numerical cost inequalities only | no hazard/exposure; doc says selection needs separate obligations | missing |
| E19 | `TransitionLedger.economical_share` | assumes single-transition baseline competitor and cost inequality | no hazard composition/exposure | missing |
| E20 | `PersistenceSelections.free_boundary_selected` | supplied price function only; no `β`/hazard | no hazard/exposure | missing |
| E21 | `PersistenceSelections` offset/no-offset price and class-count Economy (`offset_price_pos`, `no_offset_price`, `robust_iff`, `two_classes_touch_all`, `one_class_spares_one`) | supplied squared-energy/class-routing prices; no hazard composition | no common hazard/exposure model; third selection is prose | missing |
| E22 | `Execution.PersistingSelection.no_persisting_minimum`, `floor_selects` | supplied energy price/floor; no hazard composition | no hazard/exposure; floor is supplied | missing |
| E23 | Cardinality-only Economy uses (`PersistenceClosures.one_repair`, `RootRepairRule.rule_least`/`repairs_least`, `FactorRepair.repair_least`, `VacuumCellService.gauge_lines_least`, etc.) | least nonnegative count at positive price; no hazard composition | no hazard/exposure; pure count minimization | missing |

Original counts before the foundation review: **proved 6** (4 conditional comparisons + 2 counterexamples), **cited reading 7**,
**missing 10**.

### Foundation disposition

The two preceding tables record the original calls. These dispositions supersede their
foundation status. The SCOPE names give exact conditions and dependencies.

| Audit rows | Foundation result | Remaining SCOPE condition |
|---|---|---|
| U1–3, U9 | Formal permutations and full enumerations act transitively. | An application must realize the claimed action or orbit. See Supported execution contract. |
| U4–5, U20–21, U25, U31 | The 32-channel orbit is transitive. Normalized restriction is conditional on inherited weights. Weak and colour words alone preserve six types (`packet_not_transitive`). `weights_of_packet_maximin` fixes the per-slot law. The wire census is counting only. | Preparation and availability |
| U6–8, U22 | The clock cycle is transitive. `grid_reachable` uses two generators. D4 diagram permutations fix the center. `grid_exclusion_of_maximin` gives the independent selection route. | Preparation and availability |
| U10, U23–24, U32 | `maximin_iff`, `toll_of_joint_maximin`, `protocol_maximin`, `margin_maximin` determine joint counting weights under the specified objective. | Joint event exposure |
| E1–2 | Conditional survival comparisons | Comparable alternatives |
| E3, E5, E7–8 | `Main.from_survival` supplies Economy to `Main.persistence_selects` and hence `Derived.parameters_forced`. The higher-rank witness remains. | Rank exposure |
| E4, E14 | `Clock.unique_of_chart_budget`, `least_unique_clock_most_persistent` | Clock chart recovery and cost |
| E6, E10–12, E15–19 | Equal total counterexample, conditional selection or arithmetic cost inequalities | Local resource ownership, Preparation and availability, Ledger price comparison |
| E9, E20–23 | Supplied energy and gate-count orders | Action comparisons |

The downstream uses in U11–19, U26–30 and E13 retain their original status.
U31 and U32 are downstream consumers. Only their upstream implications were reviewed here.
