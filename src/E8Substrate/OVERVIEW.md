# E8Substrate — overview of checked results

Lean 4 proofs for *Persistence Mechanics of the Quantum Vacuum I: The E8 Substrate and the
Fine-Structure Constant*.

## Main result

`E8Substrate.Main.persistence_selects` (`E8Substrate/MainTheorem.lean`): from the postulates below,

* the substrate lattice is **E8**, containing two orthogonal **D4** sectors;
* the clock period is **Δ = 43**;
* every integer input of the index is forced: D = 4, ν = 16, N = 32, σ = 5, χ = 2;
* the index, read as net transitions per cycle, is

  Z = 43π + 2 + 334/(32³·5·172) + 1/(31·6·43²) − 1/167 − 2/43,
  with 137.035999212381397211 < Z < 137.035999212381397213.

`E8Substrate.Main.postulates_satisfiable`: E8 with the 43-cycle, one time direction and the sphere
satisfies every postulate, so the set is consistent. Comparison with measured α is separate
(`E8Substrate.alpha_deviations`) and is not part of the theorem.

## Canonical constants and units

| Quantity | Canonical Lean name | Source |
| --- | --- | --- |
| α | `E8Substrate.causalCoupling` | Reciprocal of the baseline index. |
| α⁻¹ | `E8Substrate.geometricIndex` | Impedance at the baseline parameters. |
| Δ | `E8Substrate.E8Values.Delta` | Baseline clock period. |
| Uniform event probability | `PersistenceMechanics.EventCount.prob` | Event cardinality divided by the sample-space cardinality. Closure makes the measure uniform (`ClosureSymmetry`). |
| Toll price | `E8Substrate.tollTerm` | Parametric impedance term. |
| Toll boundary | `TollSampleSpace`, `TollBoundaryWitness`, `embedTollBoundary`, `tollBoundaryEvent` | Baseline sample, witness, embedding and event. `uniform_toll` proves the baseline probability equals the price. |
| General Toll event | `ProtocolToll.protocolTollSuccessEvent` | Parametric finite sample. |
| Physical root-tick duration | `ClockScale.recordTick`, `mass_reading_iff`, `recordTick_period` | kappa = 1/Delta electron time units: the only tick at which `OccupancyCost.massEvents` reads a record's per-tick phase `E kappa` as its mass `E`; one period lasts one electron time unit. Any other tick fails the reading. |
| SI conversions | `SIUnits` | One rational source for each family. `electronMassMeVRat_cast` relates the two MeV types. The ParticleAction lifetime module computes electron time from these units. |
| Values facade | `E8Substrate.Values` | Single import for downstream code and e8p: E8 record names, impedance and pillar terms, readouts, SI units, and the generation type. The record entries point at `E8Values`, not at `baseline` fields. |

## Clock observation and placement

`ScheduleReconstruction.length_observer` encodes a single run of length m with an alphabet of size m+1, including periods beyond twice the active count. `Sectors.obs_injOn_iff` rules these out for a one-bit gap detector. The difference is the detector budget. Clock alignment is witnessed by `AlignedSectors.aligned_d4d4` and `ClockAlignment.clockAxisRoots_counts`. Closure equates weights on actual clock-preserving orbits (`ClockTickWeights.forward_one_orbit`, `backward_one_orbit`), excluding transformations that change the reading.

## Postulates

| Postulate | PM requirement | Lean | Consequence |
|---|---|---|---|
| Bounded-cost sets are finite | Finiteness | `Vacuum.Geometric.finite` | positive definite (`Translation.posDef_iff_finite_levels`) |
| Every one-bit distinction is readable by the substrate itself | Conservation, Closure | `Vacuum.Geometric.readable` | odd determinant (`SelfReadable.bitReadable_iff_odd`) |
| Glue elements are bits, 2Λ* ⊆ Λ | Map | `Vacuum.Geometric.bitAddressed` | with the above, unimodular |
| A nontrivial exchange law in which zero-pairing operations commute | Protocol, Causality | `Vacuum.Geometric.exchange` | even (`OrthogonalExchange.orthogonal_nontrivial_exchange_forces_even`) |
| One isometry class at the geometric rank (zero external bits) | Closure (PM-1) | `Vacuum.OneClassAtRank` | rank 8, then E8 (`RankZeroBits.oneClassAtRank_eight`, `RankZeroBits.not_oneClassAtRank_mul_eight`, `Vacuum.geometric_selects_e8`) |
| Two orthogonal irreducible bit-addressed rank-4 root sectors | Postulate B | `Vacuum.SectorPostulates` | D4 (`Sectors.sector_selection`) |
| Clock = a substrate plane; states = its discriminant group; unique geometry; gap-only observations | Closure, Map, Causality | `Vacuum.ClockPostulates` | Δ = 43 (`Vacuum.vacuum_selects`) |
| Oriented volume represents i | Paper I G | `Clifford.volume_complex_iff`, `Derived.one_time` | unique complex copy and one time direction up to sign |
| Boundary of least topological complexity | Economy (Postulate H) | `Derived.BoundaryPostulate` | sphere, χ = 2 |

`Vacuum.geometric_iff`: the first four postulates hold exactly for positive-definite, even,
unimodular, nonzero lattices. `VacuumIndependence` gives, for each postulate, a lattice meeting
every other one but not that one (hyperbolic plane, D4, A2, ℤ). At rank 16 it gives both
`E8 ⊕ E8` and `D₁₆⁺` as geometric forms (with exchange) that are inequivalent:
`D₁₆⁺` is built explicitly in `RankZeroBits` and the roots-span invariant separates it from
`E8 ⊕ E8`; adding copies of `E8` gives two geometric classes at every rank `8k`, `k ≥ 2`.

`Channels.sectorBasis` is one placement of the two D4 sectors; it is not clock-aligned.
`E8Action.AlignedSectors.alignedSectorBasis` is the clock-aligned placement with the same
`d4d4` Gram matrix (`aligned_d4d4`).

## The six terms

Each term is an expected number of transitions per cycle (`EventCount.expected_count_linear`,
unit toll by Closure). Provisioning pillars add; Protocol and Governor, defined by restricting and
coordinating other transitions, subtract (`EventCount.removal_subtracts`, `NetIndex.signs`).

| Term | Value | Meaning | Main theorems |
|---|---|---|---|
| Capacity | 43π | largest boundary a causal cycle allows, any shape; only distinctions cost. The bound needs the speed one in every direction, and ticks of E8 have it only along the axes (E8Transitions `Reach`). The same number is the largest phase of a line in one refresh (E8Action `AlignedRestPhase.line_phase_bound`) | `CapacityBarbier` owns `Capacity.capacity_is_max` and `Capacity.barbier`; `Distinctions.only_distinctions_cost` |
| Map | 2 | full 2π turns of the boundary to close (Gauss–Bonnet) | `Descartes.descartes`, `Derived.boundary_sphere` |
| Protocol | −1/167 | the one successor among the residual addresses | `PersistenceEvents.protocol_persistence`, `TollFilters.residual_card` |
| Governor | −2/43 | the boundary's turns spread uniformly over the cycle | `ImpedanceTerms.governor_uniform` |
| Toll | 334/(32³·5·172) | a transition that preserves identity, orientation and non-aliasing | `PersistenceEvents.toll_persistence`, `PersistenceCounts.toll_identity`, `Arity.three_legs_interact`, `Orientation.two_orientations` |
| Margin | 1/(31·6·43²) | one configuration among description × local tree × causal cone | `DefectDescription.description_minimal`, `ImpedanceTerms.tree_vertices`, `PersistenceCounts.causal_cone_card` |

Uniform measures come from Closure (`ClosureSymmetry.invariant_measure_uniform`).

**Not derived inside Lean:** the postulates above, and PM's definitions of the pillars (Governor
restricts transitions, Protocol coordinates them; a vertex sees only local observations, which is
Postulate I). See [`TODO.md`](TODO.md) for the missing implications.

## Occupancy footprints

`OccupancyCost.cost` defines one event as one radian of rest phase per refresh
(Δ ticks). The name m_e denotes this unit; this is a unit definition, not a
particle-mass theorem. Full cells have the baseline impedance price. In these
units the cell ledger claims πΔ plus the other pillar terms radians per refresh.
The maximum principal phase per line is πΔ (ParticleSubstrate `LineCount.line_maximum_in_events`);
physical cell realization and classical reversal counting remain separate.
Extra pillar charges are signed integers. A fixed
residual gives only countably many possible costs
(`countable_costs_at_residual`, `exists_not_cost_at_residual`).

The table records the declared species ledgers. Quark events are the whole
part of the overhead-adjusted leading term, with colour dilution for charm.
The top uses the whole part of its full volume term. The remaining charges
stay in the residual. The causal cone has `Δ² = 1849` events. Using that cone
for an occupied nucleon is the ledger assignment.

The intervals are rounded outwards. They use exact rational arithmetic,
Mathlib's 20-decimal π bounds and rational bounds on √2 from squaring.
The share is signed and is given as a percent. A zero entry is exact.

| Particle | Events | Cells | Extra pillar counts | Residual enclosure (mₑ) | Residual / total |
| --- | ---: | ---: | --- | ---: | ---: |
| Electron | 1 | 0 | — | 0 | 0% |
| Muon | 215 | 0 | Map −1 | [−6.231729, −6.231728] | [−3.013871, −3.013870]% |
| Tau | 3483 | 0 | Map −1 | −4 | [−0.115042, −0.115041]% |
| Up | 4 | 0 | — | [0.023391, 0.023392] | [0.581395, 0.581396]% |
| Down | 4 | 0 | — | [5.052631, 5.052632] | [55.813953, 55.813954]% |
| Strange | 173 | 0 | — | [10.064327, 10.064328] | [5.497699, 5.497700]% |
| Charm | 2479 | 0 | — | [0.750487, 0.750488] | [0.030264, 0.030265]% |
| Bottom | 7439 | 0 | — | [744.176608, 744.176609] | [9.093982, 9.093983]% |
| Top | 337904 | 0 | — | 0.750000 | [0.000221, 0.000222]% |
| π⁰ | 0 | 2 | Map −5 | [0.071428, 0.071429] | [0.027041, 0.027042]% |
| π⁺ | 0 | 2 | Map −5 | [9.060482, 9.060483] | [3.317248, 3.317249]% |
| K⁰ | 0 | 7 | — | [14.551201, 14.551202] | [1.494265, 1.494266]% |
| K⁺ | 0 | 7 | — | [6.848317, 6.848318] | [0.708861, 0.708862]% |
| Proton | 1849 | 0 | Toll 5 | [−12.847386, −12.847385] | [−0.699691, −0.699690]% |
| Neutron | 1849 | 0 | Toll 3, Margin −1 | [−10.316371, −10.316370] | [−0.561074, −0.561073]% |

## Layout

| Path | Contents |
|---|---|
| `E8Substrate/MainTheorem.lean` | main theorem and satisfiability |
| `E8Substrate/Vacuum.lean`, `VacuumIndependence.lean` | postulates, zero-bit E8 and clock selection, independence, rank-16 `E₈ ⊕ E₈`/`D₁₆⁺` witnesses |
| `E8Substrate/RankZeroBits.lean` | explicit `D₁₆⁺`, roots-span invariant, rank `8k` two-class theorem, `OneClassAtRank` |
| `E8Substrate/Lattices`, `RankEight`, `ThetaE8`, `E8Unique`, `Translation*`, `Postulates`, `ClaimBoundary` | lattice classification: theta series, rank divisible by 8, uniqueness of E8 |
| `E8Substrate/Splitting` | how a message splits: free exactly at right angles, the minimum stays whole, every message of cost 4 has 7 free splits and they are alike |
| `E8Substrate/Threshold` | twice the least cost is the tipping point: below it a message cannot split, at it splitting is free, above it splitting releases cost. Reason: cost 4 reaches all 256 patterns modulo 2 |
| `E8Substrate/Clock`, `ClockPlane`, `DiscriminantGroup`, `Scheduling`, `Selection`, `ClassNumber`, `ScheduleReconstruction`, `ScheduleReconstructionField` | clock, schedule window (the no-adjacent-idle hypothesis of the older route is discharged from gap-only reconstruction in `ScheduleReconstruction`), class number one |
| `E8Substrate/SelfReadable`, `Parity`, `OrthogonalExchange`, `Sectors`, `Channels`, `ChannelSymmetry` | unimodularity, evenness, sectors, channels; the uniform channel measure from E8 symmetry |
| `E8Substrate/DerivedParameters`, `E8Invariants`, `CapacityBarbier`, `CapacityEnvelope`, `CauchyPolygon`, `CircleLength`, `Distinctions`, `Descartes`, `TollFilters`, `ClosureSymmetry`, `PersistenceEvents`, `PersistenceMaximin`, `PersistenceCounts`, `DefectDescription`, `NetCost`, `NetIndex`, `Impedance*`, `PillarValues` (exact Toll and Margin), `ProtocolToll` | parameters and the six terms |
| `E8Substrate/E8Values.lean` | canonical E8 record names `D, Δ, ν, σ, χ, R_M, N`, the derived loads, and `overhead`; exported by the `E8Substrate` root |
| `PersistenceMechanics/Pillars`, `Comparison`, `PhysicalBridge` | PM failure modes, Postulate R, and conditional physical bridge lemmas |
| `E8Substrate/SIUnits` | the single source for unit conversions (CODATA 2022 `m_e`, exact `ħc` and `c`); `m_e` is the mass unit by proof (`scale_no_unique_min`), not a prediction |
| measured α comparisons | moved to the e8p layer (`E8PConstants.E8Substrate.ExperimentalComparison`); not part of the axiom-checked tree |
| `../classification/` | vendored class-number-one proof (Peter W. Murphy, Apache-2.0) |
| `../audits/` | scoped axiom audits for the research modules |

## Build and audit

Lean 4.34.1, mathlib `d13f23b` (pinned in `lake-manifest.json`). With
[elan](https://github.com/leanprover/elan):

```sh
lake exe cache get
./build.sh E8Substrate
```

`./build.sh E8Substrate` builds the library. `./build.sh audit` runs the whole-tree strict audit
(`AuditStrict.lean`: every project declaration may depend only on `propext`,
`Classical.choice`, `Quot.sound`), the readable/import audit, and the class-number audit. The
negative tests for the strict audit live under `tools/`.

## Credits

The class-number-one classification in `../classification/` is Peter W. Murphy's formalization
(https://github.com/DrMurphyIsIn/tenth-discriminant), vendored unmodified; see its NOTICE and
PROVENANCE. Built on mathlib.

## Canonical phase mass currency

`OccupancyCost.massEvents` is the single phase-to-event conversion: Delta times
per-tick principal rest radians. `massEvents_eq`, `zero_phase_not_unit` and
`unit_requires_correction` separate this unit definition from a physical mode
and its correction. Resource cost equals mode mass only with the explicit
`ledger_mass_iff` identification. Hadron and atom ledger values are unchanged.

Generic pillar failure modes are in `PersistenceMechanics.Pillars`.
`PillarNecessity.six_necessary` combines them under one explicit robust discrete
model. Generic `MinimumMargin` is also in PersistenceMechanics. The substrate root
imports the canonical upstream theorems. No substrate postulate is a premise
of the generic necessity result.

## Six-pillar presence audit

`Impedance` prices a minimal defect's pillars per cycle; the necessity of those pillars for a
record is E8Action `Execution/`. The two meet in E8Action OVERVIEW, "Necessity and price"
(Capacity: `pi Delta` two ways). `RequirementMap` is the bridge from PM's requirements to these
theorems, not a system.

## Vacuum ledger signs

Generic signs live in `PersistenceMechanics.LedgerSigns`: provisions add and
baseline-relative savings subtract. The event theorems are substrate-free
(`PersistenceMechanics.EventCount`). `NetCost` names the uncoordinated vacuum event set in `vacuumLedger`;
`vacuum_ledger_value` recovers removal accounting. The vacuum Protocol/Governor
savings do not impose a sign on every use of those pillar names in a particle.

## One-period causal cones

`PersistenceCounts.causal_cone_card` remains the canonical one-dimensional
Delta-squared theorem. The adjacent `CausalCones` namespace defines integer
k-tuples, L1 (diamond) and L-infinity (box) balls, and the event set t<n with
radius(x)<=t. `mem_ball` and `mem_cone` identify the counted sets.
`cone_card` sums disjoint time slices; the two-dimensional polynomial identities
are proved by induction for arbitrary period n, not by enumeration at 43.

| Spatial dimensions | Shape | One-period count | At Delta=43 |
| --- | --- | --- | ---: |
| 0 | either | n | 43 |
| 1 | either (same event set) | n^2 | 1849 |
| 2 | L1 diamond | (2*n^3+n)/3 | 53019 |
| 2 | L-infinity box | (4*n^3-n)/3 | 105995 |

`cone_zero`, `cone_one`, `one_dimension_agrees`, `cone_diamond_two`,
`cone_box_two` and `delta_counts` certify these rows.
`two_dimensions_not_cube` excludes Delta^3 for both two-dimensional shapes.
These are geometry theorems, not a proof that a fermion holds the cone or
pays one event per held site; ParticleAction's named `TierLedger.TierLadder` supplies that
separate F2 Capacity reading.


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Canonical glue group, nonzero key type, placed-index chart and omitted-class conversion | GenerationKeys; Channels.glueClass | E8Action labels; ParticleSubstrate clock; ParticleAction placement; ParticleConstants and ParticleTransfer | Check Generation.key/index first. A chart is not a physical family assignment. |

## Finite generation route (S1)

`RequirementMap.finite_generated_of_local_moves` proves: if elementary moves have a common finite
cost bound, the substrate is connected from `0` under them, cost sublevels are finite, and moves
compose additively (`step x y ↔ ∃ s, y = x + move s`), then `M` is finitely generated as a
`ℤ`-module. `finite_generated_of_PM_local_moves` takes finite sublevels from
`PMRequirements.finiteness` on that carrier.

Before the lattice exists, only finite sublevels is sourced from `PersistenceMechanics`
(`PMRequirements.finiteness`). The common move-cost bound, connectivity, and additive composition
are open: `Postulate.clockSchedule` is gap-only observation; Toll
(`Pillars.toll_excludes_zeno`) is a lower bound on duration, not an upper bound on move cost;
`PMRequirements.causality` is surjectivity, not orbit connectivity; and
`Requirements.requirements_not_lattice` supplies a non-additive permutation model. Locality and
reachability in `E8Action.Admission`, `NativePacketUpdate.native_local`, and
`DiscreteCausal.ReachN` are post-lattice statements.

`Address.weightedQ` gives the reverse witness on `ℤ^(∞)`: `Σ (i+1)xᵢ²` has finite cost sublevels
(`weightedQ_finite_levels`, `weightedQ_finite_cost_levels`) and is not finitely generated
(`finsupp_not_finite_generated`), but fails bit-addressing (`weighted_not_bit_addressed`) and the
common move-cost bound (`weighted_no_common_move_bound`). Thus `RequirementMap.not_S1_residual` refutes the bare implication. Bit-addressing is absent from its quantified hypotheses. The stronger question with bit-addressing remains open.

## Premise audit

A = PM rule or definition, B = proved substrate result, D = comparison convention (moved to SCOPE "Outside comparisons"), E = open choice. Numbers are SCOPE lines at baseline `97c61b17`. Each library keeps its own rows; open (E) rows are also in its TODO.
Summary and the recurring question: [E8Constants OVERVIEW](../E8Constants/OVERVIEW.md#premise-audit).

| SCOPE | Group and subject | Class | Evidence and remaining choice |
|---|---|---|---|
| 44 | Units · event radian | A | PM occupancy currency, `OccupancyCost.cost_oneEvent`. Naming the unit after an electron is D. |
| 46 | Units · root duration | B | `ClockScale.mass_reading_iff`, `ModeRecord.tick_forced` already fix 1/Δ for a nonzero unwrapped mode. |
| 58 | Units · complex history law | E | Under Paper I G, `Clifford.volume_complex_iff` derives the geometric complex copy. `euclidean_plane` shows the weaker phase requirement allows a chosen plane too. The remaining issue is how histories compose on the representation. |
| 71 | Clock · serialization | A | `Clock.least_unique_clock`: Δ ≥ 32 (one distinct state per slot, Paper I causal aliasing, `serialization_bound`), a unique clock, and Economy (every slot is a paid tick) give 43 as the least admissible period. No observation model is needed; the gap-bit route of `ScheduleReconstruction` stays as a second derivation. |

## Selection and exposure

`Main.persistence_selects` takes zero-bit Closure selection `hclass : Vacuum.OneClassAtRank s.n`, not a rank-exposure comparison. The lattice side is `RankZeroBits.oneClassAtRank_eight`, `RankZeroBits.not_oneClassAtRank_mul_eight`, and `Vacuum.geometric_selects_e8`; `VacuumIndependence.zero_bit_selection_needed` gives the rank-16 `E8 ⊕ E8`/`D₁₆⁺` witnesses. Sector, clock, signature and boundary inputs are unchanged.

PM-1 projection R3 and the class-number appendix restrict the decoder to the endomorphism order and require global recovery. `Clock.unique_of_chart_recovery` uses only constancy of the local signature at fixed discriminant and recovery on the entire positive-form fibre. `period_of_one_level` combines the single-level case with reconstructible gaps to give 43. Lean quantifies over all positive forms. The appendix concerns tori with a specified endomorphism ring, so applying it requires the domain identification in SCOPE.

Relational Time rules out an idle-run counter. `Clock.gap_bit_available` exhibits two observable gap patterns even with all channels allocated. To exclude this information one needs chart-independent scheduling or a decoder restricted to the order. Reversibility within a fixed chart does not require communicating its identity (`reversible_but_unobservable`). The alternative Economy proof `unique_of_chart_budget` now uses the same recovery theorem. `positive_price_insufficient` shows why a positive surcharge alone is insufficient.

`toll_of_joint_maximin` connects the full boundary event to the worst-claim criterion. `ChannelSymmetry.orbit_all` and `ImpedanceTerms.shift_transitive` cover the channel and clock actions respectively. See SCOPE for the joint workload still needed.
