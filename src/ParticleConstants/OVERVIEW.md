# ParticleConstants

ParticleConstants holds the fermion sector's partition coefficients. It
mirrors E8Constants, which owns the vacuum partition. The Tier Ladder splits
the fermion sector into A (held cones), B (colour record) and C (mass interface).
ParticleAction supplies the catalogue, labels, stability results and older ledgers; ParticleTransitions supplies the decays.

The Lean source is the ground truth. This map changes no theorem or value.
Status letters: D = proved for the stated objects; P = named premise or
identification; O = open. See [SCOPE](../../SCOPE.md#named-premises).

| Layer | Input / owner |
| --- | --- |
| Upstream | PersistenceMechanics, E8Substrate, E8Action, E8Constants, ParticleSubstrate, ParticleAction |
| This library | Tier Ladder subsystems, coefficients, rows (`RowTemplate`) |
| Downstream | ParticleTransfer, HadronSubstrate, PMAtoms, PMCosmology |

## Tier Ladder

The Tier Ladder is the persistence pattern of elementary fermions. Three
subsystems split the work, one per PM-3 nested rule. Each fermion row is one
six-pillar system built from their partition coefficients.

### Subsystems

| Subsystem | Rule | Decides | Tier dependence |
| --- | --- | --- | --- |
| A Ladder | 1 Capacity Partitioning | The held spacetime cone (point, line, area) | Yes (support dimension) |
| B Colour Record | 2 Reversible Encoding | Colour record: D anchors, payload eta | Shares the generation cone: its D x Delta grid is A's tier-1 provision D Delta (`Localization.colour_row`) |
| C Mass Interface | 3 Impedance Matching (PM-3 System 5) | Coupling to the scalar link; boundary terms: reference credit (Rule 1), holonomy, Toll legs | No: on when a boundary is regulated (tier >= 1) |

Main modules: `SectorCapacity`, `SectorMap`, `SectorMargin`, `ColourRecord`,
`MassInterface*`, `SectorCurrency`, `SectorLedger`, `RegulationForcing`,
`Localization`, `ColourLocalization`, `BoundaryInterface`, `UnitSubsumption`.

Charts. A's held cones are sets of `Event` (tick, two space coordinates). B's grid is the D axes
times A's tier-1 cone. C's chart is the owned boundary S^2. `ColourLocalization.embed` places A's
events in the D4 sites of ParticleAction `ColourConfinement`. There a coloured record has flux on every shell
and owns no boundary, so its localization is the whole held cone (`colour_localization`).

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
| Legs | C, Toll | sigma + chi = 7 (lepton), D (colour) | Named premises |
| Holonomy | C, Protocol | pi * chi | Named premises |
| Boundary credit | C, Rule-1 credit against Map (parent's Map pays; not a negative Map term) | chi (two boundary-point coordinates) | Named premises |
| Margin | record, Margin | Delta * marginTerm / provision | Named premises |
| Governor | record, Governor | 0 (minimal provision) | Named premises |
| Carried area | C, Capacity | valid returns per Delta^2: tau chi, b sigma, c 1 (`MassHop.held_return_counts`) | Named premises |
| Carried suppression | C, Governor | sigma per line event per boundary coordinate | Named premises |
| Return coordination | C, Protocol | D (tau, b), D - 1 (c) | Named premises |
| Carried legs | C, Toll | Delta a / (1 - a) (Delta open carried branches) | Named premises |

| Premise class | Meaning | Count |
| --- | --- | --- |
| upstream | Proved elsewhere | 44 |
| definition | Cited reading of a PM definition | 49 |
| mathematics | Standard mathematics, not proved here (no physics laws) | 4 |
| model | Not forced. Open work (`CoefficientPremises.workList`) | 0 |

No `model` premise remains. The t row's zero reserve (`y = 1`, 174.10 GeV) was excluded by the data
and retired; its reserve is the three unfired colour-read cells (`TopReserve`).

Settled by theorem: `CouplingReadout` (`MassInterface.coupling_from_response`),
one reference cell (`ColourRecord.reference_cell_selected`), `CompleteLegActivation`
(`CorrectionsII.complete_of_persistence`), `MarginRadius` (`CorrectionsII.margin_radius_selected`), own colour cadence
(`RegulationForcing.colour_cadence_not_parent`: the parent clock reads the colours apart),
zero colour time subtraction (`RegulationForcing.colour_zero_subtraction`), unanchored colour
frame and in-band reference (the vacuum reference has no colour response), and
`ColourConfigurationIdentification` (a reading of `configDim`),
`BoundaryReferenceShared` (`BoundaryCredits.credit_independent_of_chart`), and
`ConeDimensionIdentification` (`SupportDimension.held_is_support_dimension`: a tier holds the
support dimension of what it regulates), no owned colour boundary
(ParticleAction `ColourConfinement.coloured_support_unbounded`), colour localization over the whole held cone
(`ColourLocalization.colour_localization`), and the family ladder
(`MassHop.distinct_levels`, `ladder_least`: Nested Rule 2 Reversible Encoding at the mass interface).

Held dimension equals the support dimension of the regulated coordinates; support
dimensions stop at 2 (`no_support_dimension_three`), so the tier above boundary is the
budget level. Which tier each generation holds follows from its mass link: `MassHop.closing_pattern` (no, some or only long branches) priced by `PersistenceMechanics.BranchPricing` gives point, line, area (`refresh_pricing`, `ladder_order`). Quarks: after the ParticleAction chart fixes the up-quark link is the neutrino's and the down-quark link the electron's (`EPLabelGen.links_follow_sector_links`); with the rest rule (a record at rest sits on a pure time step; those exist only at the first generation, `MassHop.time_steps_first_generation`, `rest_on_time_steps`) and the family ladder (a family's generations need distinct levels by Reversible Encoding, `MassHop.distinct_levels`; Economy takes the least such levels, `ladder_least`) the patterns give leptons and down quarks 0, 1, 2 and up quarks 0, 2, 3 (`MassHop.down_pattern`, `up_pattern`, `declared_tier_sets`). The tier-1 coefficient is A's fresh count sigma per held event (`RegulationForcing.lepton_row`). A has no fresh tier-2 coordinate (`TierTwoGap.A_has_no_fresh_two`) but keeps its line (`Localization.line_inside_area`); the tier-2 area is C's carried subsystem: carried area (Delta^2 per valid return: chi for tau, `MassHop.held_return_counts`), Governor suppression of self-aliasing (`Localization.carried_suppression`), coordinated returns D (`MassHop.third_return_coordination`) and carried legs Delta a/(1-a). The hop data is the same on all ten aligned clock placements up to glue-key labels (`tools/mass_hop_placements.py`); each is the certified placement moved by a word of clock-silent reflections, which keeps every clock reading (`ClockSymmetry.moveBy_preserves_clockReading`, `moved_placements_aligned`, `moved_placements_distinct`). The neutrino link ends on the map-invisible channel, so the charged interface gives nu no ladder (`MassHop.neutrino_link_unread`).

`RegulationForcing.forced_fresh_bounded` needs eligible-displacement coverage only through
its target tier. The full-admission `forced_fresh` is its specialization, with the same fresh
set and no duplicated forcing proof. Finite composite instances use the bounded theorem;
physical admission remains separate from support typing (HadronAction `ClosedHold`).

`GenerationSharesCone` is a row premise (shared-cone floor), not a coefficient premise.

### Generations

The canonical upstream type has three keys (`E8Substrate.Generation.card`).
ParticleSubstrate `GenerationClock` supplies their clock geometry. `silent_tier_square` gives silent-root counts 0, 2, 8 = 2 n^2 at the
reordered keys (observation only). These silent roots are the in-phase lepton mass hops
(`MassHop.in_phase_hops`); the hop key is the generation key (`MassHop.hop_key`). The
open item is the key-to-tier map.

`RegulationForcing` termination and the deleted `GenerationCount` tried to derive
the count inside A. They are superseded.

### Rows

One template (`RowTemplate.row`): held provision less the unit, plus pillar terms switched on by the record (tier; closing branch or carried; owned boundary). e, mu and tau are instances (`row_e`, `row_mu`, `row_tau`; switches from `MassHop`, `lepton_switches`). Colour rows use the same template with colour legs D and no owned boundary (`row_s`, `row_c`, `row_b`, `row_u`, `row_d`).

The provision rule for every row: the held provision is the largest hold the record runs; what lies
inside it is not added again, and what another record books is credited (Rule 1). b's carried hold
contains its cone (`colour_cone_inside_carried`); d's closure contains its cone and u's, and u books
its own. Protocol: the owner of a sphere saves its covering on a closing path (mu `-pi chi`).

| Row | Tier | A | B | C | Status |
| --- | --- | --- | --- | --- | --- |
| e | 0 | 1 (unit, Margin floor) | none | none | Unit by definition |
| mu | 1 | sigma * Delta | none | reference credit -chi, holonomy -pi chi, legs (sigma+chi) a/(1-a) | Conditional (`row_mu`) |
| tau | 2 | carried area chi Delta^2; A line sigma Delta; carried suppression -chi sigma Delta (`Localization.carried_suppression`) | none | reference credit -chi, legs as mu; Protocol -D (`third_return_coordination`), no holonomy (`loop_within_refresh`), carried legs Delta a/(1-a) | Conditional (named premises); 3477.3675 against 3477.37(18) |
| s | 1 | colour line D Delta (`colour_row`) | colour record | legs D a/(1-a); no holonomy (no owned boundary) | Conditional (`row_s`) |
| b | 2 | carried area held in sigma directions, cone inside it (`colour_carried_term`, `colour_cone_inside_carried`) | colour record | Protocol -D, carried legs; no credit, no holonomy, no suppression (`colour_requires_nothing`) | Conditional (`row_b`) |
| c | 2 | colour line D Delta plus carried area Delta^2 in one direction (`charm_return_profile`) | colour record | Protocol -(D - 1) (`charm_return_coordination`), carried legs | Conditional (`row_c`, `held_return_counts`, `charm_closing_is_time`) |
| t | saturation | budget level `v/√2` | not read by colour (`TopReading.top_unread`: decays before one colour read) | `y² = 169/172`: the three unfired colour-read cells reflect (`TopReserve.top_reflects_three`) | `TopReserve.top`: 172.578 GeV against 172.57(29), +0.03 sigma; reading from Decay `TopWidth.top_width_bound` |
| u | 0 | colour cone D at rest (one closing time step, `MassHop.rest_on_time_steps`) | colour record | none at tier 0 | `row_u`; ms/mu = 42.757 (`sOverU_value`; data about 42.9) |
| d | 0 | the closure 2 pi chi (runs every boundary stream, `LightPair.down_runs_every_stream`) less u's cone D, booked by u (Rule 1) | colour record | none at tier 0 | `row_d`, `downRow`; ms/mud = 27.220 (`s_over_mud`; FLAG 27.23(10)), mu/md = 0.4669 (`u_over_d`), ms/md = 19.965 (`s_over_d`). Rests on `CoveringAtRest` (runner includes, owner saves) and `BoundaryHolonomyOwnsPath` |
| nu | none | no ladder (read at the map-invisible right partner) | none (colour singlet) | none (`neutrino_link_unread`) | No selected provision. See [Neutrino rows](#neutrino-rows) |

Comparison scales (`ReadoutScale`): charged leptons and t on shell (t because colour never reads it,
`TopReading`); colour rows (u, d, s, c, b) only as ratios at one common scale, the part that persists.

### Decays

Lepton decays are in ParticleTransitions, which reads these rows.

### Exports

Rows to records (`RowRecord`): at the physical tick one mode record holds at most `pi Delta` (about 135) electron masses (E8Action `ModeRecord.single_line_iff`), so a row needs `lines m = ceil(m/(pi Delta))` lines: e 1, mu 2, tau 26 (`electron_lines`, `muon_lines`, `tau_lines`). The electron is one line: its light record with the row as light mass has all six pillars at the physical tick (`electron_record_six_pillars`). The muon is a composite of its coordinate lines (`muonComposite`): its provision `sigma Delta` is `Delta` events on each of five coordinates, one line each (a phase of `1` per tick); the row's toll and margin are the interface overhead, under `1/100` per tick (`muonBinding_lt`); with a coherent binding its lines, binding and interface hold with no cells of its own (`muon_binding_holds`); whether it persists is its whole's question (`muon_persists_iff`), unlike the nucleon (Hadrons `nucleon_binding_capacity`). The general row composite (`linesComposite`, `lines_binding_holds`): lines at the physical tick, each within `beta <= pi`, with an overhead at most `(n + 1)(pi - beta)`, hold with no cells of their own. The tau: the carried suppression leaves its two area coordinates less `sigma Delta`, thirteen lines each, `26` lines (the minimum, `tau_lines`); overhead (two tolls and margin) under `1/100` per tick (`tauBinding_lt`); `tau_binding_holds`, `tau_persists_iff` (persists iff its whole does; it decays).

Leptonic screening (`LeptonScreening`): the W and Z read the electric coupling at their own mass, screened by the lighter charged records. From the lepton rows, the substrate's `alpha` and the tree Z, `deltaAlphaE8` lies in `0.0312 .. 0.0315` (`deltaAlphaE8_bounds`; standard leptonic value `0.0315`): the leptonic part of `Delta r` in E8Constants `WZOnShell`.

`Values` exports the lepton rows and their certified enclosures (`RowTemplate.rowBounds`, `row_bounds`) and the scale-free colour ratios `bOverS`, `cOverS`, `bOverC` (54.028, 11.795, 4.580; lattice 53.93(12), 11.766(30), 4.577(8)). `tools/e8p` renders them.

### Errors found and fixed

| Error | What went wrong | Fix |
| --- | --- | --- |
| Wrong owner | Boundary terms were built with A's tier rule | Moved to C (`BoundaryInterface`) |
| Double duty | chi was both C's boundary and A's tier-2 increment | A keeps no tier-2 coordinate (`TierTwoGap`); tau's area is C's carried subsystem (`MassHop.third_area`) |
| Wrong pillar | tau's line term was sought in Toll, which only adds | Moved to the carried subsystem's Governor (`Localization.carried_suppression`) |
| Double count | Unit billed for isolated rows only; Margin added on top of the electron floor | `UnitSubsumption` |

The meanings of 2: dim S^2 (reference credit), chi(S^2)
(holonomy), two orientations (Toll boundary legs; the two carried copies of the
tau area), chi(S^0) (tier-2 slice ends, a retired A-side candidate).


## Neutral record

The three PM-3 rules separate the questions of allocation, retained information
and transmission. The charged readers fail at the locked singlet
(`MassHop.neutrino_unread_by_all`). The following tests use the active record.

| Rule | Result for ν₂ and ν₃ | Status |
| --- | --- | --- |
| Aν Capacity Partitioning | One sector on each non-reference pair gives 28 services after reference booking. Each pair reaches 8 exclusive and 12 common services (`NeutralRows.residual_reach`). | The charged occupation of those addresses and the neutral claims are open. |
| Bν Reversible Encoding | The active offset is −1 or −3 steps. With one turn per period and principal tolerance π, the optimal linear correction gains are 2/43 and 6/43 (`relative_steps`, `clock_character`, `SectorMargin.cheapest_record`). | Conditional on retaining that internal phase and using the rest tolerance. The reference has zero drift. |
| Cν Impedance Matching | The projected endpoints cycle with readings −1, −2, +3. The literal product of locked transfers vanishes (`internal_cycle`, `locked_cycle`). | No positive depth law follows. |

**Capacity.** `neutral_long_pattern` uses the same test as `MassHop.lepton_pattern`.
Four ν₂ packets have three long branches and four have four. Every ν₃ packet
has four. The charged muon has a closing option on every packet. That switch
fails for ν₂. The ν₃ pattern resembles tau, but the charged carried hold and
legs pay for an interface absent here. `third_visits` counts coordinated
attempts. None of these counts assigns an address. Under exchange symmetry
a full equal split of the twelve common services would give 14 each before
charged use. `CapacityPartitioning.symmetric_share` requires interchangeable
claims, and `Service.cycle_balance` requires a demand schedule. Neither selects
the requests. PM-3 §6 subtracts boundary storage and gauge load for gravity.
Its residual is specific to that workload.

**Transmission.** A repeated internal coordinate changes its channel label at
each junction. Even free relabelling cannot pass amplitude through the locked
link. The maintenance swap reflects the incoming record
(`OpenReferenceFlow.exchange_reflects`). For an independent relay,
`DepthEvents.required_handoffs` prices compulsory crossings once counted.
A full unit-step clock loop requires at least 43. A reciprocal pair of
integer-depth legs has even total (`reciprocal_depth`). Neither condition
makes the projected cycle a route.

**Active route.** `NeutralRows.relay_pack` uses the existing companion
to distinguish the two banks. It can cycle active packets while fixing
every static endpoint. A bare root collides with a sterile input
(`relay_needs_tag`). This is a reversible endpoint construction. Its
intermediate timing and its execution during correction remain unspecified.
The product of any three scalar edge weights is independent of the starting
generation (`relay_turn`). Three shifts therefore supply neither a relative
price nor evidence for three admittance crossings.

**Clock tests.** An operator commuting with the active drift alone is
diagonal (`drift_commutant`). Adding the companion on the doubled internal
chart permits just two silent index changes along the directed cycle,
both from ν₃ to ν₁ (4 → 1 and 6 → 0). The actual shift retains its index
(`paired_matches`). When the active root includes its spacetime part,
twice its clock reading plus the internal companion reading has disjoint
support on ν₃ and ν₁ (`whole_edge_separated`). These are tests of specified
additive clocks. A driven comparison can exchange phase with its environment.

**Address test.** `no_vector_claim` excludes all twelve shared residual
vector services for exact matching of a lepton label on either bank.
The third active vector is already on the booked axis. A claim on an
off-axis service needs a carrier other than the lepton label itself.

**Clock difference.** The offset itself has a different address from the
lepton label. In the reference → clock → third → reference direction,
`offset_carriers` identifies U, K and −(U+K) as signed index 6 transported
through classes 0, 2 and 1. K is the doubled internal part of cu. Its
reading −2 cancels the spacetime contribution +2. Under direct coordinate
matching U has one off-axis vector address in each sector. K has none
(`offset_service`). Only the sector serving {0,2} serves its class under
the split schedule. The vector chart supplies no choice of code for that
class. The same transported coordinates occur on the static colour-2,
sign-1 chart (`charged_address`). This identifies a possible collision,
without establishing simultaneous occupation.

**Shortest silent paths.** `silent_inventory` exhausts the 22 silent roots.
Their internal projections are drawn from 0, ±U, ±K. From the all-in-phase
reference packet there are four U steps into the clock chart. Each can
continue by cu into the third chart (`silent_paths`). Every two-step
silent realization of U+K uses cu and a U step (`silent_minimum`).
A moving root can realize U+K directly (`direct_moving_path`).
Counting silent root additions gives 1 and 2 only under the shortest
silent path reading. These endpoint counts do not measure transmitted
layers or simultaneous capacity claims. In particular there is no reason
to multiply both the price and the attenuation by a path count.

**Assembly.** `NeutralRows.linear_assembly` specializes `SectorMargin.refresh_cost_eq`
and `RowTemplate.row` at one unit of elapsed time. With allocated capacity A
in electron units and transmitted fraction C, the provision is C·A·2|r|/43.
For common positive C the ratio is 3 A₃/A₂. This leaves two inputs in SCOPE,
the active relay and the residual allocation. No neutral masses are exported.

## Source and record rules

Use `Values` for public Tier Ladder exports. ParticleAction `Values` retains catalogue
and lifetime exports. `Coefficients` is a source registry, not a
second numeric export API. The existing named premises and derivation limits
move with their modules; this split does not close any open mechanism.

Working notes stay in
Lean docstrings; retired code stays in git history. The A/B/C assembly layer's unused results
(audits, typed candidates, no-go examples; about 500 declarations and five modules) were deleted on
2026-12-07; what remains is cited by `RowTemplate`, `Coefficients`, `CoefficientPremises`, this
OVERVIEW or another library.

### Closed mechanism questions

| Question | Answer | Reference |
| --- | --- | --- |
| Which chart carries the boundary references | It does not reach any value | `BoundaryCredits.credit_independent_of_chart` |
| Record W and R | W = one event, R = the held provision | `CoefficientPremises` (`margin`: `MarginQuantum`, `MarginRadius`) |
| Primitive A/B/C ownership | Every coefficient has one fixed owner | `Coefficients.entry` (owner field) |
| Colour Protocol | A moving colour record carries its covering in its line (s, c, b book none); a colour pair at rest books it | ParticleConstants TODO, u and d rows (`CoveringAtRest`) |

## Tried and retired

| Approach | Why retired | Reference |
| --- | --- | --- |
| Toll non-aliasing as the source of tau's -sigma Delta | PM-1's sign rule: Toll spends, only Governor and Protocol lower a count; under Toll's uniform measure the exclusion is sigma Delta / D, not sigma Delta | `PersistenceCounts.restriction_lowers`; now `Localization.carried_suppression` (Governor) |
| Worldline double-count, per-tick exclusion, Margin-distinction and parent-funding readings of tau's line term | Inconsistent unit, wrong multiplicity, gives chi Delta^2, or no PM rule | ParticleConstants TODO history in git |
| Two-wall Protocol 2 pi | One eigenmode spans both chiralities; a 2 pi rotation gives one sign | Tier Ladder v2 review |
| Tier-1 leg count sigma; one-flip Protocol pi | Wrong subsystem (A rule applied to C) | `BoundaryInterface` |
| chi * Delta^2 as tau's tier-2 term | chi belongs to C | `TierTwoGap` |
| Generation count derived in A | Count is upstream (`GenerationClock`) | `CoefficientPremises` |
| Generation tier from A-side geometry (lazy walk, cone over the silent span, tier = silent dimension, silent packets, breaker count) | The spacetime walk is generation-blind: key zero, same counts at every key | ParticleSubstrate `LineCount.root_zero_key`, `root_counts_at_key`; `GenerationClock.tier_not_silent_dimension`; ParticleAction `TierLedger` |
| Full silent span as the tier-2 holding | A held four-dimensional region exceeds the budget | `Localization.budget_between_volume_and_four` |
| Up shift from a conjugate-link orientation flip | The two isospin links are antipodal (`MassHop.isospin_links_antipodal`), orientation reversal is PM-1's invisible symmetry, and relative to the vacuum link it is the e/d link that is reversed, not u | `MassHop`, `E8Constants.LinkMass.link_charge_one` |
| A-side tier-2 area from complete endpoint comparisons on cone slices (`TierTwoRegulation`, `SliceBoundary`, `NerveReading`) and its midpoint line price | A has no fresh tier-2 coordinate and the walk is generation-blind; the tier-2 area comes from carried mass-link round trips | `TierTwoGap.A_has_no_fresh_two`, `MassHop.refresh_pricing`; modules deleted, git history |
| Top saturation from hop-leg reserve (short forward leg of the up third generation) | The left-right hop is the record's internal step, not Rule 3's bulk-to-boundary interface, so its legs carry no reserve meaning | `MassHop`; PM-3 System 5 |
| Hop lag statistics alone as the tier | Index 1 is a point (rest packet), but indices 0 and 2 scale alike (about Delta by final separation, Delta^2/2 by swept region) under both Economy and uniform branches. Nested repair also fails: the return half-step of a hop reads the negative, so an out-of-phase hop is always undone by the return and failures never nest | `MassHop.rest_packet_iff`, `in_phase_per_packet` |


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Generation masses: the Tier Ladder (`RowTemplate`, `MassHop`); mass-operator structure for mixing (`GenerationDiagonal`) | GenerationKeys; ParticleSubstrate clock/typed walk; ParticleAction placement | `Values` exports to e8p; ParticleTransfer uses `GenerationDiagonal` for mixing | Check the switches (`lepton_switches`) and the pillar terms here. |

**Light pair clock.** `LightPair.pair_clock` works for either direction naming and every colour. A fixed u singleton leaves its set on the first refresh. Tracking parity instead keeps u inside the d boundary. Under Common boundary clock (SCOPE), the runner uses π of the boundary's 2π per refresh, with 4π for the boundary over the two-refresh return. Containment alone does not establish shared physical service.

## Neutrino rows

**Neutral comparison at rest.** The reference ν₁ has zero rest price on the
exact repair reading (`ClockSites.gauge_stream_repair`, `VevEvent.time_never_fires`).
The sterile vacancy is locked at every step (PM-5, `ReferenceLink.sterile_singlet`,
`LockedChannel.locked_channel_decouples`). Per-tick link opportunities therefore
cannot be read as first-order transfer amplitudes. Being outside repair does
not by itself make a comparison fire. With exactly the same lock, unitary
diagonal transports realize every active flag from zero to one
(`NeutralRows.locked_flag_range`). This tests the lock alone.

**Return test.** `MassHop.bestReturnC` and `branchesC` on sign 0 give the
following possible attempts after `ReturnCoordination.newEvents` merges
coincident returns and removes the paid refresh. These are lattice paths.
They do not authorize transport through the locked endpoint.

| Neutral record | Placed key | Four packets | Other four packets |
|---|---|---|---|
| ν₃ | 2 | No extra visit | Tick 42 |
| ν₂ | 0 | Tick 0 | Tick 42 |

`NeutralRows.third_visits` and `clock_visits` count packets without choosing
a distribution. At the maintained origin a clock-residue comparison has
zero flag. Hence the two lists of bills agree up to permutation for **any**
common price and flag by tick (`clock_only_tie`). This includes a common
minimum or equal weighting. Even if tick zero fires, the exhaustive ν₂
bill exceeds the ν₃ bill by exactly four tick-zero charges
(`clock_only_excess`). A positive price there goes in the wrong direction
for a heavier ν₃. This argument leaves comparisons of packet content or
a separately derived unequal occupation law open.

**Read versus correction.** `comparison_bill` prices a specified flag read
at supplied depth and share. The linear correction price is in
[Neutral record](#neutral-record). The return test above concerns possible
visits only. It assigns no charge or saving to a closing branch.

**The occupied Dirac channel has three zeros.** For a free link on the
independent packet payload, charge conservation is the commutator in
`WalkCharge.wall_charge_iff`. On the static bank only `MassHop.leptonR 0`
has the active neutrino's charge (`NeutralRows.endpoint`). This is exactly
the map-invisible colour singlet (`MassHop.neutrino_unread_by_all`).
Consequently every generation block of any charge-preserving effective
link from occupied static channels to the active neutrino vanishes
(`occupied_zero`). The adjoint gives the reverse statement. This covers
arbitrary intermediate routes if they return external charge and leave
this same free Dirac interface. A charged final spectator, an enlarged
neutral bank or a same-wall term changes the problem.

This zero requires no tuned detuning. In the projected glued model,
`VacancyProjection.neutral_zero_after_projection` lifts each active basis
vector to a full zero mode for every invertible cycle and arbitrary
label-wise flips. Their light projections are independent. Both gaps
vanish, their ratio is undefined and no neutral eigenframe is distinguished.
This does not establish that the projected wire exhausts the physical row.

**Reader and persistence.** The active neutral has a weak partner
(`CatalogueVertices.neutral_matter_observable`). The static vacancy has
zero hypercharge flag at every phase (`ProtocolFlagCosts.hyperchargeFlag_static_neutral`).
`ChargedInsertion.select_static` at none can isolate that slot by coherent
comparison. Neither a selector nor the reference-dependent writer counts
in `WireReferenceCost.neutral_slot_tolls` supply a propagating partner or
a mass coefficient. `MassTermLaw.dirac_one` prices an allowed insertion
conditional on pairing. The lepton-axis restrictions exclude the competing
Majorana mechanisms under their maintenance contract.

**Wall support in motion.** PM requires a coherent Protocol in the
robust moving model. Its two components need not be opposite walls.
`NeutralMotion.spin_action` restricts the full undetuned E8 line at
kinetic vector (−x,0,−z) to `ChiralityConvention.physicalBackground`,
the two spin components of the weak second wall. The first wall is
empty. The generator has diagonal z, −z and off-diagonal x. For xz ≠ 0
the positive mode occupies both spin components and E² = z²+x².
Removing motion removes both terms. Its rest vector is in the exact
kernel and the weak projector fixes it. This uses the reference spin
subspace, without identifying a moving particle with the stationary
reference itself.

`NeutralMotion.persists` constructs an actual `ModeRecord` for every
positive tick τ with Eτ ≤ π. Its trace comes from the full exponential
on the occupied state. `AdmittedExecution.six_pillars` therefore gives
Capacity (principal band), Margin (open site cell), Map (unit correction),
Protocol (kinetic spin coupling), Toll (positive tick floor) and Governor
(conserved norm). This strengthens `NeutralRows.one_wall` beyond a ray
test. It is a family of examples, with no claim about all momentum
directions in a fixed spin basis. The energy argument called m in
`MovingRecord.lightMode` is x here, a momentum component.

**Fixed walk.** The equal-detuning Wilson root walk is a different
restriction. `NeutralMotion.detuned_support` proves that every nonzero
Hamiltonian eigenvector at nonzero equal detuning occupies both walls.
At fixedRates and fixedWilsonPoint, any nonzero kinetic vector forces
this detuning (`fixed_support`). Equality of the scalar with its rest
maximum would require all three cosines to be one, killing the vector.
Wall support here includes gapped spin coordinates. It does not certify
a second occupied light packet or a sterile right partner.

**Two walls in motion are compatible with zero rest mass.** On axis 2
at momentum t, `WilsonRoots.vector_axis` and `scalar_axis` give
z = −velocity sin(t), d = curvature (cos(t)−1) at fixedWilsonPoint.
Write g = `DetuningGap.lightGap d`, so g(g+1) = d². In the order
(wall 1 spin 0, wall 1 spin 2, wall 2 spin 0, wall 2 spin 2),
the two columns (d,0,g,0) and (0,g,0,d) restrict the full Hamiltonian
to the generator with drives ±z and exchange g
(`NeutralAxial.restriction`). They are orthogonal with equal norm
and each spans both walls when d ≠ 0. These are effective components.

`NeutralAxial.persists` gives a persisting execution on that full
Hamiltonian for nonzero z,d in the principal band. Its energy satisfies
E² = z² + g². The Protocol coupling g is positive in motion and the
rest gap is exactly zero. The embedding itself vanishes at d = 0,
where the independent rest kernel applies. `NeutralAxial.no_floor`
gives, for every positive tick and f > 0, such an execution with
0 < |J| < f on the continuous momentum cell. No finite-volume momentum
grid or fixed nonzero drive is assumed. `null_mode_decoheres` excludes
zero exchange at unequal drives with both components occupied. Inferring
positive rest mass additionally requires a momentum-independent exchange
identified with that mass. The site disturbance in ModeRecord constrains
position. `MinimumMargin` would need a separately justified disturbance
of the relative components and a gain law before it could price J.

**Neutral consequence.** These spin results apply with a spectator
neutral label. Identifying the physical packet transport with either
free model remains a premise. In particular, the Wilson operator acts
on spin and walls, whereas the occupied projection removes a static
packet label. Do not identify these spaces from dimension alone.
Neither kinetic coupling supplies a generation-dependent rest term.
If the projected channel exhausts the row, all three rest masses vanish
and no vacuum mass phase separates them. If the paired resonant channel
is admitted instead, the lightest zero survives at rest and the other
two need the carrier inputs below. A required two-light-wall record with
constant coupling would need an additional mass interface as in the
charged case. The neutral ladder supplies none.

**What restoring the partner buys.** These are alternative interfaces.

* At fixed invertible crossing y, static identity and active diagonal
  entries m(g)y(g) give active Schur Gram diag(m²) for any real triple
  (`paired_profile`). Thus even rank and ordering are free there.
  This is an existence witness at zero energy, without admission of
  arbitrary flip prices or identification with full nonzero energies.
* `tools/neutral_spectrum_test.py` checks the unit-product family,
  degeneracy, ratio limit, local lift and paired Gram symbolically.
  The family tests the spectral constraints, without presuming every
  carrier choice passes a separate physical capacity or price test.

**Can a lepton transfer book the floor?** The dressing premise registers
the loss only. There is no path-specific registration on a surviving 12,
13 or 23 transfer. The stated common outlet Gram assigns each normalized
incident column loss weight 1/516 per visit. At a common event price c,
n visits would book expected cost nc/516 for any column. Neither c in
rest units nor a compulsory visit count per resting neutral refresh is
specified by conditional loss. With zero visits this booking is zero.
Even a compulsory common charge would have no splitting information.

Downstream, ParticleTransfer `LeptonBooking.no_split` tests unequal
diagonal charged-output prices as well. Coherent return through the
proposed matrix cannot turn those into distinct diagonal neutral prices.
This comparison adds no import or assumption to the row calculation.
A neutral-specific off-diagonal operator or a separately maintained
neutral reader lies outside that test. No Tier Ladder subsystem or
registered transfer examined here supplies a generation-resolved rest
floor. The neutral mass source remains a named premise.

**Row boundary.** `NeutralRows.unheld` reduces the existing
`RowTemplate.row` to P with tier, carry and savings absent. A missing
reader does not set P to zero. A physical provision needs an admitted
local interface and conversion. PMNS still needs the relative eigenframe, and NearestGap
needs actual energies.

**Static endpoint test.** `NeutralRows.gauge_fixed` fixes the right neutral vector at any amplitude under weak, colour and hypercharge actions. `gauge_bill` therefore gives zero state-flag cost for every finite schedule of finite words, even if prices and visits vary by generation. This excludes a positive floor from that entire class of readers. It leaves active interactions and comparisons outside that class unconstrained. See Neutral rest comparison kernel in SCOPE.

## Operational reading of the rows

RowAction.electron_booking and line_action evaluate the canonical mode and
composite bookings. With tick τ, horizon T and comparison toll c, each line
contributes c T sin²(Eτ/2) times the input squared norm. Interface overhead
is added once per tick. RowAction.shell proves that the complete six-pillar
test on MovingRecord.LightParams at the physical tick is equivalent to
ε² ≤ (π Δ)² − m². kinetic_excess gives E − m = ε²/(E + m) for m positive.
identify_mass_sq recovers m² at known motion and tick from the normalized
principal flag. The argument is conditional on this coherent family.

Use line_action with five coordinate lines and muonBinding, or 26 lines
and tauBinding. A's provisions, B's payload and C's boundary corrections
enter through RowTemplate and the interface. They are not extra charges
on top of the resulting row. Arbitrary part parameters need not sum to
the row mass. The whole still needs the persistence premise in
muon_persists_iff or tau_persists_iff, and a physical passive realization
before interpreting a supplied whole as a local execution.

RowAction.kinetic_response gives the fourth-order error bound for every
normalized eigenmode with the stated dispersion. Its quadratic displacement
coefficient is ε² + m². RowAction.mass_family shows directly that all
positive mass parameters up to one pass the same six tests at ε = 1.
This counterfamily supplies no neutrino species identification.

RowAction.occupied_fraction applies WeakField.clockSpeed to the actual
line intake and demand. It gives 1 − E/(π Δ). occupied_order proves
strict decrease with squared motion at fixed mass. This is available
capacity for that record. The substrate tick has not been rescaled.

### Mass frames (retired 2026-12-15)

The hop-record mass operators give the same ordered eigenbasis for down, up and charged
leptons, so CKM = identity under a common ladder identification. A static input must reach two
different active outputs for an off-diagonal mass Gram entry. The module `MassFrames` is
retired; git keeps it. See ParticleAction OVERVIEW, "Lessons from the node and flavour work".

