import E8Action.Machine.WalkSpeed
import E8Action.Machine.InterferenceReadout
import E8Action.Machine.CarrierEvents
import E8Action.Machine.CarrierCost
import E8Action.Machine.CarrierResponse
import E8Action.Machine.BranchPulseContract
import E8Action.Machine.RefreshSchedule
import E8Action.Machine.ReferenceMaintenance
import E8Action.Machine.CoherentRecordRestoration
import E8Action.Machine.CoherentRefresh
import E8Action.Machine.RecordTransport
import E8Action.Machine.WalkRecordTransport
import E8Action.Machine.WalkReferenceCoupling
import E8Action.Machine.WalkReferenceProtocol
import E8Action.Machine.WalkReferenceCycle
import E8Action.Machine.OpenReferenceFlow
import E8Action.Machine.PrimitiveRecordBoundary
import E8Action.Machine.CoherentPreparation
import E8Action.Machine.AxisHop
import E8Action.Machine.SliceHop
import E8Action.Machine.ConstantControls
import E8Action.Machine.ProfileControls
import E8Action.Machine.RootWordControls
import E8Action.Machine.FiniteRootWordControls
import E8Action.Machine.FiniteConfigurationControls
import E8Action.Machine.EdgeLocality
import E8Action.Machine.ConfigurationControls
import E8Action.Machine.D4EdgeSeparation
import E8Action.Machine.NativeConsistency
import E8Action.Machine.CompactLimits
import E8Action.Machine.MatterContinuum
import E8Action.Machine.FactorRepair
import E8Action.Machine.RootMaintenance
import E8Action.Machine.CarrierRootGate
import E8Action.Machine.ReferenceClassHop
import E8Action.Machine.RecordFeedbackBoundary
import E8Action.Machine.CarrierReferenceCycle
import E8Action.Machine.CarrierProbe
import E8Action.Machine.ClockControlledRoot
import E8Action.Machine.MatchedLatticeProbe
import E8Action.Machine.ScheduledReadout
import E8Action.Machine.ReadoutGateBoundary
import E8Action.Machine.ParityReadoutCircuit
import E8Action.Machine.InBandRootReadout
import E8Action.Machine.RootTransfer
import E8Action.Machine.RootTransferPhase
import E8Action.Machine.RootTransferAccounting
import E8Action.Machine.RootBranchEncoding
import E8Action.Machine.RootPulseEvents
import E8Action.Machine.ActualRootRepair
import E8Action.Machine.RootWalkEncoding
import E8Action.Machine.RootCarrierWalk
import E8Action.Machine.RootCarrierCycle
import E8Action.Machine.RootReferencePreparation
import E8Action.Machine.ReferenceSourceBoundary
import E8Action.Machine.NativeCarrierProtocol
import E8Action.Machine.NativeCarrierState
import E8Action.Machine.NativeReferenceBackground
import E8Action.Machine.FullCarrierIdentification
import E8Action.Machine.CarrierParity
import E8Action.Machine.CarrierTriality
import E8Action.Machine.CarrierWeyl
import E8Action.Machine.SubstrateWeylRoots
import E8Action.Machine.OrthogonalRootPhase
import E8Action.Machine.OddCarrierPhase
import E8Action.Machine.ReferenceWalkParity
import E8Action.Machine.NativeLocalityBoundary
import E8Action.Machine.ReferenceSampling
import E8Action.Machine.SummedReference
import E8Action.Machine.RecordSupply
import E8Action.Machine.HomogeneousRouting
import E8Action.Machine.ReadoutAdditivity
import E8Action.Machine.NativePacketLinks
import E8Action.Machine.NativePacketRouting
import E8Action.Machine.NativeRootGenerators
import E8Action.Machine.NativeCoherentLinks
import E8Action.Machine.NativePacketUpdate
import E8Action.Machine.IndependentRegisters
import E8Action.Machine.RegisterPrograms
import E8Action.Machine.RegisterHamiltonian
import E8Action.Machine.RegisterInteraction
import E8Action.Machine.ChiralRegisterCurrent
import E8Action.Machine.ClockDynamics
import E8Action.Machine.RegisterControl
import E8Action.Machine.RegisterExchange
import E8Action.Machine.RootOrderComparison
import E8Action.Machine.CoherentGate
import E8Action.Machine.GluedRegister
import E8Action.Machine.VectorEvenFrame

/-! Native E8 carrier, register and transport operations.

## Native machine map

The native E8 finite machine: reversible constructions over the substrate's
carrier/register/reference/record state, with exact all-state readout. Entry
points are theorem names, not exhaustive lists. It includes the native carriers,
registers, references, records, roots and clock, with their reversible update
and readout theorems.

The machine and the E8Action finite proofs share a build layer. Import
`E8Action.Machine` to use its full interface. Import an individual module to
use a smaller part of it. [Open work](TODO.md).

```sh
./build.sh lean E8Action.Machine.CarrierEvents
./build.sh fast E8Action
```

## Base dependency

The machine uses E8Substrate's channel, lattice, clock and cost results. It
shares the E8Action build layer and uses its finite operator, dynamics and
comparison proofs. The [dependency audit](../AuditDependencies.lean)
keeps the machine upstream of E8Constants and packet transport.

## Areas

The native crossing entry points are `E8Action.GluedRegister.crossing_word_glued` and
`CarrierTriality.glued_triality_step`. See the
[transport overview](OVERVIEW.md) for their role in a node handoff.

| Area | Modules | Result and retained inputs |
| --- | --- | --- |
| Carriers and events | `CarrierEvents`, `CarrierParity`, `CarrierWeyl`, `CarrierResponse` | Internal D4 geometry and reversible coordinate certificates. Spacetime spin is a separate factor in KA TypedModes. Word lengths are certificates, not minimum prices. |
| Even carrier records | `VectorEvenFrame` | Complete four-dimensional even pair basis of the actual vector carriers (`isometry`, `range_iff_even`), orthogonality to the odd contrasts, the coordinate stabilizer's `1 + 3` orbits, and explicit simple-root words writing its markers. These modes are stationary under the existing odd-compressed wall completion. |
| Registers and readout | `IndependentRegisters`, `RegisterPrograms`, `RegisterHamiltonian`, `RegisterInteraction`, `RegisterControl`, `ChiralRegisterCurrent` | Generic supplied banks, tensor readout, occupation-dependent hops and controls. Physical preparation and admission remain inputs. |
| Roots and reference | `RootTransfer`, `RootTransferPhase`, `RootTransferAccounting`, `RootBranchEncoding`, `RootPulseEvents`, `ActualRootRepair`, `RootOrderComparison`, `RootReferencePreparation`, `ReferenceSourceBoundary`, `NativeCarrierProtocol`, `NativeCarrierState`, `NativeReferenceBackground`, `FullCarrierIdentification`, `ReferenceSampling`, `SummedReference`, `ReferenceWalkParity` | Lazy statistical root transfer, restoring words, stationary-reference classification, one-hot lift and conditional minimization. Physical preparation and source contracts remain inputs. |
| Records and supply | `RecordTransport`, `WalkRecordTransport`, `RecordSupply`, `RecordFeedbackBoundary`, `PrimitiveRecordBoundary`, `OpenReferenceFlow`, `WalkReferenceCoupling`, `WalkReferenceProtocol`, `WalkReferenceCycle`, `RootWalkEncoding`, `RootCarrierWalk`, `RootCarrierCycle`, `WalkSpeed` | Exact FIFO retention, `live_at_site`/`clean_supply`/`open_orbit_forever`, and finite ring return. An indefinite source is not derived from closed finite-memory persistence (`OpenReferenceFlow`). |
| Clock | `E8Substrate.E8Values`, `ClockDynamics`, `ClockControlledRoot` | The period is the substrate `Δ = E8Values.Delta` (`E8Substrate.E8Values.Delta`); the four-phase schedule is unitary on coherent clock amplitudes (`ClockDynamics`). Physical calibration and primitive prices remain inputs. |
| Completed carrier controls | `E8Action.ClassBlindFlip`, `E8Action.RootCliffordCompletion`, `E8Action.CompletedCarrierPhase`, `E8Transfer.SelectiveCarrierRouting` | Common root programs for all five internal rotations, a common odd i phase with even-sector identity, and completed Hermitian internal generators. A one-wall spatial factor is a selective neighbour route, on-site beta echo and inverse route, with exact all-state readout and original support. The selector has a root-circuit construction; admission of spatial routing on its spectral projector is a separate joint-control input. Ordinary shuffles and on-site operations cannot supply that split. Physical gate admission, clock and primitive tariffs, wall crossing and the complete walk remain open. |
| Native packet / locality | `NativePacketUpdate`, `NativePacketRouting`, `NativePacketLinks`, `NativeCoherentLinks`, `NativeLocalityBoundary`, `NativeRootGenerators` | The native E8 packet subsystem's transport/continuity contracts and finite-range boundary. Admission holds under `Admission`'s rule (`native_conserving`, `native_local`). |
| Refresh events | `RootMaintenance` | The reference-maintenance task model's swap is a root reflection on a two-carrier cell at the job's site (`encode_swap`, `event_is_root`); the minimal restoring schedule is one root event per required resource (`canonical_is_root`). |
| Repair events | `FactorRepair` | A root event acts in one non-abelian factor and the abelian phase rides on its amplitude, so a repair needs an event per displaced factor (`events_ge`) and Economy takes exactly that many (`repair_least`). On a colour and weak singlet any root event acts through its phase, so the singlet's repair is one event (`singlet_least`). Premise: a displacement in one factor is undone by one event. |
| The microscopic hop | `AxisHop`, `SliceHop`, `CarrierRootGate` | An axis step `2eⱼ` is not a root; it is a word of two roots, six of them (`axis_words_count`). Within a tick the hop is the equal-weight sum of the four in-slice words (one orbit of the slice symmetries); the other two each run the clock backwards for one event (`slice_uniform`, `clock_words_reverse`). The comparison gate's coherent step is one root reflection run for a quarter period (`root_gate_unitary`). |
| Controls from the substrate | `ConstantControls`, `ProfileControls`, `RootWordControls`, `FiniteRootWordControls`, `EdgeLocality`, `ConfigurationControls`, `D4EdgeSeparation`, `FiniteConfigurationControls` | The C² control one-forms are the gauge-field configuration (rates of the root-cost generators), and controls exist for supplied link data. Homogeneous links come from constant controls; a site-varying rate along one generator from a smooth profile; an ordered four-root pass from `RootWordControls`, and any finite ordered root program from `FiniteRootWordControls`, including repeated passes and the empty word. Slots remain inside the same middle half. `single_pass_word`, `single_pass_controls`, `four_profile` and `four_rate` recover the previous construction; `listWord_append` preserves concatenation order without commuting roots. An edge's link depends only on the controls along it, smooth Urysohn bumps glue the edges, and the middle of a `D₄` edge misses every other edge (a mixed reversal would give odd coordinate sum). So, given a finite configuration of distinct `D₄` edges with supplied finite root programs of independently varying lengths, there are C² controls whose realizations carry that data (`FiniteConfigurationControls.d4_configuration_realized`): smooth interpolation of supplied finite data, not a reconstruction of unique controls from measured links and not by itself a physical realization. |
| Continuum premises from the substrate | `NativeConsistency`, `CompactLimits` (with `E8Action.CompactTransport`) | Transports of a compactly supported C² connection are cubically consistent with it and it is `C^{1,1}`. A smooth cutoff gives the configuration's controls compact support, so the substrate's configurations meet those premises (`d4_configuration_consistent`). `ref_limit_c2`, `sum_limit_c2`: the reference-sampled limits with the links as transports, no separate consistency premise. |
| Matter in the continuum | `MatterContinuum` (with `E8Action.ScalarTransport`) | `scalar_limit_c2`: for the transports of a compactly supported C² connection and a compactly supported C² field, the event-priced scalar density converges to `Z_φ Σ_μ ‖(∂_μ + A_μ)Φ‖²` with no further premise. `spinor_hop`: a spinor hop weighted by `Γ` is `h·Γ(∂_v + A_v)Φ + O(h²)`. So the substrate's scalar and spinor fluctuations carry the continuum operators `−D²` and `γ·D` whose spectra `RunningResponse` uses. |

## Interpretation boundary
Build success certifies the conditional reversible constructions, not physical
identification. **Supplied:** banks/occupancies, amplitudes, the *payload* charge
operator, preparation of the initial reference, gate admission, clock calibration
and the price *scale*.

**Derived** E8/persistence content: carrier parity (statistics), the reference
chirality and charge (`ReferenceAnchor.reference_charges`), the clock period
(`E8Substrate.E8Values.Delta`), the exact maintenance/supply identities, the open and infinite-domain conditions for uninterrupted
arbitrary-disturbance restoration in the retained routing
(`HomogeneousRouting.forever_iff_open`, `forever_needs_infinite`) and the minimum-execution cost
(`ReferenceMaintenance.minimum_executable_cost`).

The [boundary audit](OVERVIEW.md#node-registration-records-and-decay) distinguishes these
updates from disposal of exported records.
-/
