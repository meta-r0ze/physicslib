# PMFermionConstants

PMFermionConstants holds the fermion sector's partition coefficients. It
mirrors PMConstants, which owns the vacuum partition. The Tier Ladder splits
the fermion sector into A (held cones), B (colour record) and C (mass interface).
EP supplies the catalogue, labels, stability results, older ledgers and decays.

The Lean source is the ground truth. This map changes no theorem or value.
Status letters: D = proved for the stated objects; P = named premise or
identification; O = open. See [SCOPE](../../SCOPE.md#named-premises).

| Layer | Input / owner |
| --- | --- |
| Upstream | PersistenceMechanics, PMSubstrate, PMAction, PMConstants, KA, EP |
| This library | Tier Ladder subsystems, coefficients, rows, v1/v2 records |
| Downstream | PMFlavor, PMHadrons, PMAtoms, PMCosmology |

## Tier Ladder

The Tier Ladder is the persistence pattern of elementary fermions. Three
subsystems split the work, one per PM-3 nested rule. Each fermion row is one
six-pillar system built from their partition coefficients.

### Subsystems

| Subsystem | Rule | Decides | Tier dependence |
| --- | --- | --- | --- |
| A Ladder | 1 Capacity Partitioning | The held spacetime cone (point, line, area) | Yes (support dimension) |
| B Colour Record | 2 Reversible Encoding | Colour record: D anchors, payload eta | Shares the generation cone |
| C Mass Interface | 3 Impedance Matching (PM-3 System 5) | Coupling to the scalar link; boundary terms: Map credit, holonomy, Toll legs | No: on when a boundary is regulated (tier >= 1) |

Main modules: `SectorCapacity`, `SectorMap`, `SectorMargin`, `ColourRecord`,
`MassInterface*`, `SectorCurrency`, `SectorLedger`, `RegulationForcing`,
`Localization`, `BoundaryInterface`, `UnitSubsumption`.

### Partition coefficients

`Coefficients` holds one entry per coefficient. `CoefficientPremises`
classifies every premise behind it.

| Coefficient | Owner, pillar | Value | Status |
| --- | --- | --- | --- |
| Line capacity | A, Capacity | pi * Delta (`capacityTerm`) | Proved identity |
| Tier-1 configuration | A, Capacity | sigma per line event | Named premises |
| Colour multiplier | A/B, Capacity | D per cone event | Named premises |
| Payload | B, Map | eta = 171/172 | Named premises |
| Budget | C, Capacity | B = vevRatio / sqrt 2 | Named premises |
| Per-leg price | C, Toll | a / (1 - a), a = causalCoupling | Named premises |
| Legs | C, Toll | sigma + chi = 7 | Named premises |
| Holonomy | C, Protocol | pi * chi | Named premises |
| Boundary credit | C, Map | chi (two boundary-point coordinates) | Named premises |
| Margin | record, Margin | Delta * marginTerm / provision | Named premises |
| Governor | record, Governor | 0 (minimal provision) | Named premises |
| Tier-2 area | A, Capacity | candidate only | Underived |
| Tier-2 line | A, Capacity | candidate only | Underived |

| Premise class | Meaning | Count |
| --- | --- | --- |
| upstream | Proved elsewhere | 23 |
| definition | Cited reading of a PM definition | 35 |
| mathematics | Standard maths or physics, not proved here | 5 |
| model | Not forced. Open work (`CoefficientPremises.workList`) | 14 |

Leading-term `model` premises: configuration support typing,
`ConeDimensionIdentification`, key-to-tier map, `LocalizationByBoundary` (sigma);
no owned colour boundary (D); `ReserveMarginIdentification`,
`ZeroReserveIdentification` (B). The payload eta has no `model` premise left.

Settled by theorem: `CouplingReadout` (`MassInterface.coupling_from_response`),
one reference cell (`ColourRecord.reference_cell_selected`), `CompleteLegActivation`
(`CorrectionsII.complete_of_persistence`), `MarginRadius` (`CorrectionsII.margin_radius_selected`), own colour cadence
(`RegulationForcing.colour_cadence_not_parent`: the parent clock reads the colours apart),
zero colour time subtraction (`RegulationForcing.colour_zero_subtraction`), unanchored colour
frame and in-band reference (the vacuum reference has no colour response), and
`ColourConfigurationIdentification` (a reading of `configDim`),
`BoundaryReferenceShared` (`BoundaryCredits.credit_independent_of_chart`).

`ConeDimensionIdentification` sets the held dimension of tier n to n. KA `SilentFrame`
agrees at tiers 0 and 1 (silent span rank 0, 1) and disagrees at tier 2 (rank 4).
`GenerationSharesCone` is a row premise (shared-cone floor), not a coefficient premise.

### Generations

The canonical upstream type has three keys (`PMSubstrate.Generation.card`).
KA `GenerationClock` supplies their clock geometry. `silent_tier_square` gives silent-root counts 0, 2, 8 = 2 n^2 at the
reordered keys (observation only). These silent roots are the in-phase lepton mass hops
(`MassHop.in_phase_hops`); the hop key is the generation key (`MassHop.hop_key`). The
open item is the key-to-tier map.

`RegulationForcing` termination and the deleted `GenerationCount` tried to derive
the count inside A. They are superseded. `SliceBoundary` keeps the slice-boundary facts
(tier 2 slice boundary S^0 with two ends; Euler-net prices under the named
`NerveReading`).

### Rows

| Row | Tier | A | B | C | Status |
| --- | --- | --- | --- | --- | --- |
| e | 0 | 1 (unit, Margin floor) | none | none | Unit by definition |
| mu | 1 | sigma * Delta | none | -chi, -pi*chi, (sigma+chi) a/(1-a) | Conditional (v2) |
| tau | 2 | tier-2 object underived | none | as mu | Underived |
| s | 1 | D * Delta / eta | colour record | colour Protocol in [0, pi] | Conditional (v1 interval) |
| b | 2 | D * Delta^2 / eta via shared cone | colour record | as s | Underived (cone tier comes from tau's tier) |
| t | saturation | budget level | weight ~0 | y = 1 | Conditional |
| u, d, c | - | - | - | - | Not derived (first-generation kernel; charm shift) |

### Recorded comparisons (tools/e8p only; not inputs)

| Row | v1 (Round 13) | v2 |
| --- | --- | --- |
| mu | 210.869, +1.98% | 206.768272, -5.5e-8 relative |
| tau | 3902.14, +12.2% | excluded |
| s | [169.87, 173.01], -7.2% to -5.4% (MS-bar) | normalization shift only |
| b | [7435.2, 7438.3], -9.2% (MS-bar) | flagged underived |
| t | 340,669.6, +0.88% | 340,712 |

v1 and v2 records are permanent. Full output: `tools/e8p/e8p_output.txt`,
`e8p_output_v2.txt`. The v2 boundary reassignment was noticed with the v1
muon miss in view; its justification is PM-3 System 5.

### Errors found and fixed

| Error | What went wrong | Fix |
| --- | --- | --- |
| Wrong owner | Boundary terms were built with A's tier rule | Moved to C (`BoundaryInterface`) |
| Double duty | chi was both C's boundary and A's tier-2 increment | tau and b marked underived (`TierTwoGap`, `SubsystemAudit`) |
| Double count | Unit billed for isolated rows only; Margin added on top of the electron floor | `UnitSubsumption` |

The four meanings of 2 (`SubsystemAudit`): dim S^2 (Map credit), chi(S^2)
(holonomy), two orientations (Toll boundary legs), chi(S^0) (tier-2 slice ends,
A-side candidate).


## Source and record rules

Use `Values` for public Tier Ladder exports. EP `Values` retains catalogue,
legacy mass and lifetime exports. `Coefficients` is a source registry, not a
second numeric export API. The existing named premises and derivation limits
move with their modules; this split does not close any open mechanism.

The freeze verifiers read the original commits (v1 c0ff3d3, v2 ff95d5b).
Manifests and saved comparison output remain permanent. Current module paths
can change without rewriting the historical record. Working notes stay in
Lean docstrings; retired code stays in git history.

## Tried and retired

| Approach | Why retired | Reference |
| --- | --- | --- |
| Two-wall Protocol 2 pi | One eigenmode spans both chiralities; a 2 pi rotation gives one sign | Tier Ladder v2 review |
| Tier-1 leg count sigma; one-flip Protocol pi | Wrong subsystem (A rule applied to C) | `BoundaryInterface` |
| chi * Delta^2 as tau's tier-2 term | chi belongs to C | `TierTwoGap` |
| Generation count derived in A | Count is upstream (`GenerationClock`) | `CoefficientPremises` |


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Generation mass readings: Tier Ladder, MassHop, GenerationDiagonal, LightSplit and CriticalLoop/CriticalSpectrum | GenerationKeys; KA clock/typed walk; EP placement; PMAction generic spectra/Schur laws | PMFlavor consumes mass results; downstream composites consume the established ledger APIs | Check physical admission, carriers, detuning, held region and currency here. Clock geometry alone does not set these. |


## Generation-chain move and exception inventory

| Module | Old library | New library / status | Reason |
| --- | --- | --- | --- |
| GenerationKeys (new canonical home) | — | PMSubstrate | Existing types/charts/cardinality/equivalence moved here; no new physical index choice |
| GenerationDiagonal | PMAction | PMFermionConstants | Mass reading; unused transitive imports removed below; duplicate crossing result cites InterWallDiagonal |
| LightSplit | PMAction | PMFermionConstants | Mass split reading; ReferenceWallFactorization needs CompositeSchur, not this import |
| CriticalLoop | PMAction | PMFermionConstants | Generation-loop mass/deficit reading |
| CriticalSpectrum | PMElementaryParticles | PMFermionConstants | Only consumer of CriticalLoop; mass adapter, not catalogue identity |
| GenerationCurrent | PMAction | PMFlavor | Mixing/current reading; unused imports removed from DetunedWire and UndetunedWall |
| GenerationWeak | PMConstants | PMFlavor | Only EventTransfer consumes it; charged-current generation interpretation |
| Generations | PMAction | kept | Lowest packet/omitted-class identity and reversible encoding; GenerationVacuumChoice and KA SubstrateSchedule use them |
| GenerationEncoding | PMAction | kept | Lowest packet/omitted-class identity and reversible encoding; GenerationVacuumChoice and KA SubstrateSchedule use them |
| GenerationLabel | PMAction | kept | Key-parametric label conservation; ReferenceRouting, SignFlip and ExchangeAxis use them. Glue copies removed; root_move_conserves is canonical |
| GenerationSector | PMAction | kept | Key-parametric label conservation; ReferenceRouting, SignFlip and ExchangeAxis use them. Glue copies removed; root_move_conserves is canonical |
| GenerationWalls | PMAction | kept | Canonical wall/class encoding and support; PMConstants/KA users prevent upward moves |
| GenerationOrientation | PMAction | kept | Canonical wall/class encoding and support; PMConstants/KA users prevent upward moves |
| GenerationParity | PMAction | kept | Canonical wall/class encoding and support; PMConstants/KA users prevent upward moves |
| GenerationHistory | PMAction | kept | Packet identity/history encoding, no mass/key reading; InCycleEvent uses it |
| InterWallDiagonal | PMAction | kept | Generic crossing/traceless algebra used by LabelInsertion; canonical crossing_changes_generation |
| CyclicSeesaw | PMAction | kept | Generic cyclic matrix/Schur algebra used by ColourWallCrossing and CrossingScale |
| CompositeSchur | PMAction | kept | Generic block Schur algebra used by ExactZeroMode and higher mass readings |
| NormalizedSchur | PMAction | kept | Actual importer JointVacuumGap; the inventory no-user claim is false |
| LightLeakage | PMAction | kept | Generic Hilbert residual and Clifford hop lemmas, no generation label/clock data; not duplicate readings |
| ZeroModeCoupling | PMAction | kept | Generic Hilbert residual and Clifford hop lemmas, no generation label/clock data; not duplicate readings |
| ReferenceDetuning | PMAction | kept | Generic eight-component stationary-wall algebra; WilsonRoots, SectorPillarsCPG and OtherWallStationary need it |
| ChiralLightBand | PMAction | kept | Generic projected wall spectrum; WallCurrentWeights and GappedGluedCrossing need it |
| DetunedWire | PMAction | kept / split | Matrix operator stays generic; single_wall_class interpretation moves to FC GenerationDiagonal |
| ReferenceWallFactorization | PMAction | kept | Generic symbolic matrix identities: KA FixedWalk.forward_factorization uses the factorization; DetunedWire uses the rotation/undetuned operator algebra. Key-indexed physical masses are read in FC |
| ReferenceWallRotation | PMAction | kept | Generic symbolic matrix identities: KA FixedWalk.forward_factorization uses the factorization; DetunedWire uses the rotation/undetuned operator algebra. Key-indexed physical masses are read in FC |
| UndetunedWall | PMAction | kept | Generic symbolic matrix identities: KA FixedWalk.forward_factorization uses the factorization; DetunedWire uses the rotation/undetuned operator algebra. Key-indexed physical masses are read in FC |
| GenerationClock | PMKAutomaton | kept | Clock/key geometry and generation-blind walk; local charts now use GenerationKeys |
| GenerationIndex | PMKAutomaton | kept | Clock/key geometry and generation-blind walk; local charts now use GenerationKeys |
| SilentFrame | PMKAutomaton | kept | Clock/key geometry and generation-blind walk; local charts now use GenerationKeys |
| LineCount | PMKAutomaton | kept | Clock/key geometry and generation-blind walk; local charts now use GenerationKeys |
| TypedModes | PMKAutomaton | kept | Geometry/placement retained; duplicate nonzero/raw key aliases deleted |
| ClockSymmetry | PMKAutomaton | kept | Geometry/placement retained; duplicate nonzero/raw key aliases deleted |
| WallCrossing | PMKAutomaton | kept | Geometry/placement retained; duplicate nonzero/raw key aliases deleted |
| EPSpine | PMElementaryParticles | kept | Catalogue/placement retained; type, index and key tables moved to the substrate; bridge here; wallClass now cites the canonical incidence chart |
| EPLabelGen | PMElementaryParticles | kept | Catalogue/placement retained; type, index and key tables moved to the substrate; bridge here; wallClass now cites the canonical incidence chart |
| GluedExcursions | PMElementaryParticles | kept | Catalogue/placement retained; type, index and key tables moved to the substrate; bridge here; wallClass now cites the canonical incidence chart |
| ChannelPlacement | PMElementaryParticles | kept | Catalogue/placement retained; type, index and key tables moved to the substrate; bridge here; wallClass now cites the canonical incidence chart |
| ControlledGluedRegister | PMElementaryParticles | kept | Catalogue/placement retained; type, index and key tables moved to the substrate; bridge here; wallClass now cites the canonical incidence chart |
| GenerationIndexBridge | PMElementaryParticles | kept | Identity, geometric adapters, conservation and placement; no physical family selected |
| GenerationOrbits | PMElementaryParticles | kept | Identity, geometric adapters, conservation and placement; no physical family selected |
| FullGenerationOrbits | PMElementaryParticles | kept | Identity, geometric adapters, conservation and placement; no physical family selected |
| TrialityWalk | PMElementaryParticles | kept | Identity, geometric adapters, conservation and placement; no physical family selected |
| FootprintNoGo | PMElementaryParticles | kept | Identity, geometric adapters, conservation and placement; no physical family selected |
| TierLedger | PMElementaryParticles | kept | Both immutable manifests reference them; legacy comparison ledgers |
| LeptonMasses | PMElementaryParticles | kept | Both immutable manifests reference them; legacy comparison ledgers |
| QuarkMasses | PMElementaryParticles | kept | Both immutable manifests reference them; legacy comparison ledgers |
| KoideSelection | PMElementaryParticles | kept | Both immutable manifests reference them; legacy comparison ledgers |
| KoideSplit | PMElementaryParticles | kept | Both immutable manifests reference them; legacy comparison ledgers |
| SubstrateLedger | PMElementaryParticles | kept | Both immutable manifests reference them; legacy comparison ledgers |
| SpeciesFootprints | PMSubstrate | kept | Legacy resource ledger also used below FC by running constants and later composites |
| MassHop | PMFermionConstants | kept | Mass-hop/held-record/partition readings; MassHop placedKey copy removed |
| LocalizationFloor | PMFermionConstants | kept | Mass-hop/held-record/partition readings; MassHop placedKey copy removed |
| CoefficientPremises | PMFermionConstants | kept | Mass-hop/held-record/partition readings; MassHop placedKey copy removed |
| GenerationBreaking | PMFlavor | kept | Mixing and physical family assignment; consumes canonical identity instead of defining it |
| GenerationLink | PMFlavor | kept | Mixing and physical family assignment; consumes canonical identity instead of defining it |
| GenerationPersistence | PMFlavor | kept | Mixing and physical family assignment; consumes canonical identity instead of defining it |
| ThirdGenerationMixing | PMFlavor | kept | Mixing and physical family assignment; consumes canonical identity instead of defining it |
| ExchangeConventions | PMFlavor | kept | Mixing and physical family assignment; consumes canonical identity instead of defining it |
| ReferenceFlavour | PMFlavor | kept | Mixing and physical family assignment; consumes canonical identity instead of defining it |
| LightSpectrum | PMKAutomaton | PMAction | Generic parameterized matrix spectrum; only PMAction imports. KA SectorPillarsCPG/FlipReadPricing and EP SectorStability need it below FC |
| CarrierRatio | PMKAutomaton | PMAction | Generic carrier/spectrum ratio identities; KA RestSchedule needs them below FC |
| SharedFlip | PMKAutomaton | PMFermionConstants | Typed mass-rate counterexample; no lower-layer consumer, only the former KA root |

### Key convention bridge

`PMElementaryParticles.ChannelPlacement.generation_key_bridge g z hz` proves
`libraryIndex (internalKey z) = g` iff
`ClockAlignment.glueKey z = (PMSubstrate.Generation.key g).val`, for every
coset root z. It relates the actual p/t/s and a/c/beta pairings through the
existing matchingGlueKey chart. The internal libraryIndex now composes that
chart with the canonical Generation.index, rather than copying its lookup table. It does not falsely equate raw parity pairs
on arbitrary lattice vectors. `MassHop.hop_key` now uses the SAME canonical
key as EP, with no local placedKey table. The tier-order and omitted-class
indices are explicit cyclic reindexings of that chart, not new generations.

The canonical source is `PMSubstrate.GenerationKeys`: `Glue`, `Generation`,
`Generation.key`, `index`, `omittedIndex`, `packetToKey` and `keyEquiv`.
No physical family, mass rate, hierarchy or numeric value changes in this split.


## Critical generation loop: determinant, Margin and the deficit

| Result | Lean object | Scope |
| --- | --- | --- |
| Economy is a critical loop | `PMFermionConstants.CriticalLoop.critical_iff`, `economy_is_critical`, `zero_detuning_critical` | For delta nonzero, det(delta*1+cyc kappa)=0 iff prod(kappa)/(-delta)^3=1. At delta=0 use the product-zero test instead of division. |
| Sign of a deficit | `gain_sign`, `deficit_determinant`, `raw_deficit_determinant`, `opposite_deficit_determinant`, `wrong_sign_no_zero_mode` | Normalized gain 1-eps, or RAW signed gain -(1-eps), gives det=eps*delta^3. A negative normalized gain gives det=(2-eps)*delta^3 and is not near a zero mode at eps=0. |
| Criticality does not force zero metric Margin | `critical_positive_margin` | An explicit critical loop lies inside a viable interval with positive infDist to its complement. Spectral zero and a physical non-viable boundary are not identified by the tree. Generic fragility is applicable only after a boundary identification; it supplies arbitrarily small fatal perturbations, not failure under every nonzero perturbation. |
| Deficit lifts the determinant | `forwardDeficit`, `forward_deficit_det`, `forward_deficit_nonsingular`, `deficit_nonsingular` | The specified real forward path has det M=-eps*(1-eps)*t^6*k^6. For k,t>0 and 0<eps<1 it is nonsingular. This is not a selection or persistence requirement for eps. |
| Coefficient and finite error | `linearCoefficient`, `coefficient_four`, `ratio_error_identity`, `conditional_ratio_error_bound`, `coefficient_from_heavy`; PMFermionConstants `PMFermionConstants.CriticalSpectrum.coefficient_matches` | The critical determinant-response coefficient is c(t)=2t^4/[(t^4+t^2+1)(sqrt((t^4-1)^2+4t^2(t^4+t^2+1))-|t^4-1|)]. At t=4, 0.05820<c<0.05821. The operator's heavy-mode variation estimate is still needed to assert its full quadratic-error spectrum law. |

The finite bound is explicit: for nonnegative eps,P,L, D0>0, D>=D0/2 and
|D-D0|<=L*eps,

`|eps*(1-eps)*P/D - eps*P/D0| <= 2P(L+D0)/D0^2 * eps^2`.

For the real forward path P=t^6*k^6 and D=m2^2*m3. The critical denominator
D0 supplies c=P/D0. This is a CONDITIONAL ratio bound: no unproved perturbation
bound for the actual nonzero singular modes is silently supplied. The specified
path is real; a general complex carrier perturbation needs its own invariants
and spectral estimate. PMFermionConstants `PMFermionConstants.CriticalSpectrum.product_coefficient_four_lt_one` and
`unit_product_limit_four_impossible` show that the determinant coefficient of m1*m3/(eps*m2^2) is below one at fixed
t=4. Thus the proposed unit coefficient is not the exact fixed-t first-order
coefficient; a large-t approximation would be an additional limit.

### Existing deficit candidates (no candidate is selected)

| Candidate | Existing Lean object | Derived eps_loop? | Implied m1/m2 |
| --- | --- | --- | --- |
| Substrate Margin term / noise floor | `PMSubstrate.marginTerm`, `PersistenceEvents.corrections_as_probabilities` | None: a substrate event weight is not a relative determinant deficit or a particle failure boundary. | None without the missing map. |
| VEV axis shares | PMConstants `VevNoise.noise_share`, `VevReadout.normalized_share` | None: shares are Y/3 under the stated repair/symmetry premises, with a VEV readout; no generation-loop deficit identification follows. | None. Substituting Y or Y/3 for eps would be a new premise. |
| Fixed walk rates / Wilson point | KA `FixedWalk.fixedRates`, `fixedWilsonPoint_eq` | None: the bare kinetic/Wilson cancellation is not the relative interacting carrier-cycle deficit. | None. |
| Node legs and passage weights | PMAction `NodeElimination`; KA `NodeCarriers`, `SectorToll` | None: passage amplitudes, admittances and event prices are distinct from the loop's relative determinant deficit. | None. |
| Physical non-viable set and disturbance / correction execution | Generic `Pillars.fragility`, `MinimumMargin`; KA `ColourMap.ReferenceRecord` | Not supplied for the generation loop. Criticality alone does not construct it. | None until that boundary and perturbation are derived. |

First-generation mass as a Margin effect is therefore an open identification,
not a theorem requiring a deficit for persistence. No eps value or measured
comparison is introduced here.
