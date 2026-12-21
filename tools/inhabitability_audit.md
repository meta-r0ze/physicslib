# Inhabitability audit (2026-12-21)

Lean proves anything from a hypothesis that cannot be inhabited. This audit lists the
premise structures, reading/postulate/identification bundles and global Prop hypotheses used in
`src/` (excluding `src/PersistenceMechanics/Execution/`, under active edit, and treating the
vendored `src/classification/` library as read-only). Counts by class:

| Class | Count | Meaning |
|---|---:|---|
| Contradictory | 4 | fields inconsistent; `IsEmpty`/`False` proved or supplied by the library’s own steps |
| Cheap | 11 | easy instance built near the definition in this commit |
| Inhabited | 21 | constructed instance or existence proof already in the library |
| Unknown | 7 | no instance supplied; what an instance needs is stated |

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
| `E8Action.CoulombKernel.Kernel` (neutral-source form) | `singleton_kernel`; conditional harmonic condition `HarmonicKernelConstants` |
| `E8Action.CoulombKernel.HarmonicKernelConstants` | `harmonicKernelConstants_of_connected`; singleton instance |
| `PersistenceMechanics.UnitaryPillars.UnitaryProtocol` | `openPairBinding` (HadronAction), `movingProtocol` instances |
| `PersistenceMechanics.ReturnCoordination.ReturnBinding` | `RowRecord.tau_return_binding` witness |
| `ParticleSubstrate.Components` family (`Clock`, `NodeRegisters`, `Controller`, `RootPulses`, `Receiver`, `Links`, `Payload`, `Reference`, `Readout`, `Records`, `Boundary`, `Maintenance`, `EPEndpoint`) | explicit constructors `clock`, `nodeRegisters`, `controller`, `rootPulses`, `receiver`, `links`, `payload`, `reference`, `readout`, … (conditional on supplied Prop fields) |
| `ParticleConstants.SectorMap.ReferenceCost` | `Localization.unitEventCost` |

## Unknown (no instance supplied)

| Candidate | What an instance needs |
|---|---|
| `E8Action.GeneratorConstraints.Data` | finite site/index/carrier data with injective root positions, sector-compatible root set and unitary symmetry; `Admissible` is inhabited only once `Data` is supplied |
| `E8Action.AmplitudeTrace.Basis` | an explicit orthonormal basis `e` of `ker (D p m)` for the chosen `p,m,ι`; the theorem does not construct it |
| `E8Action.MassGap.SlabGap.Regime` | connected finite graph with a generating plaquette family of bounded slab degree; `regime_of_small` gives it once those graph/plaquette inputs are supplied |
| `E8Action.MassGap.HessianGap.Region` / `PathSystem` | supplied finite region and length/energy data satisfying the Hessian bounds |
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
