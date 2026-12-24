# ParticleConstants

`RowRecord.serial_priced_unit` identifies one refresh of owned visits with the electron row at phase 1/Δ.

ParticleConstants holds the fermion sector's partition coefficients. It
mirrors E8Constants, which owns the vacuum partition. The Tier Ladder splits
the fermion sector into A (held cones), B (colour record) and C (mass interface).
ParticleAction supplies the catalogue, labels, stability results and older ledgers; ParticleTransitions supplies the decays.

The proof uses `RefreshCost.serial_record` at every tick and
`serial_unit_iff` at the end of the refresh. The price per visit is
specified as eigenphase. Selecting a serial eigenray at the required
phase remains open.

The Lean source is the ground truth. This map changes no theorem or value.
Status letters: D = proved for the stated objects; P = named premise or
identification; O = open. See [SCOPE](../../SCOPE.md#named-premises).

| Layer | Input / owner |
| --- | --- |
| Upstream | PersistenceMechanics, E8Substrate, E8Action, E8Constants, ParticleSubstrate, ParticleAction |
| This library | Tier Ladder subsystems, coefficients, rows (`RowTemplate`) |
| Downstream | ParticleTransfer, HadronSubstrate, PMAtoms, PMCosmology |

## Tier Ladder

[ParticleAction.MassHop](../ParticleAction/MassHop.lean) enumerates the
lattice branches. [ParticleConstants.MassHop](MassHop.lean) prices them
and assigns held tiers.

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
| Carried area | C, Capacity | valid returns per Delta^2: tau chi, b sigma, c 1 (`ParticleConstants.MassHop.held_return_counts`) | Named premises |
| Carried suppression | C, Governor | sigma per line event per boundary coordinate | Named premises |
| Return coordination | C, Protocol | D (tau, b), D - 1 (c) | Named premises |
| Carried legs | C, Toll | Delta a / (1 - a) (Delta open carried branches) | Named premises |

| Premise class | Meaning | Count |
| --- | --- | --- |
| upstream | Proved elsewhere | 44 |
| definition | Cited reading of a PM definition | 49 |
| mathematics | Standard mathematics, not proved here (no physics laws) | 4 |
| model | Not forced. Open work (`CoefficientPremises.workList`) | 0 |

No row is classed `model`. The t row's reserve is the three unfired colour-read cells (`TopReserve`),
given that cells are allocated by colour before the outcome is known (`TopReserve.blind_allocation`; SCOPE,
Top read allocation).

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
(`ParticleConstants.MassHop.distinct_levels`, `ladder_least`: Nested Rule 2 Reversible Encoding at the mass interface).

Held dimension equals the support dimension of the regulated coordinates; support
dimensions stop at 2 (`no_support_dimension_three`), so the tier above boundary is the
budget level. Which tier each generation holds follows from its mass link: `ParticleAction.MassHop.closing_pattern` (no, some or only long branches) priced by `PersistenceMechanics.BranchPricing` gives point, line, area (`ParticleConstants.MassHop.refresh_pricing`, `ParticleAction.MassHop.ladder_order`). Quarks: after the ParticleAction chart fixes the up-quark link is the neutrino's and the down-quark link the electron's (`EPLabelGen.links_follow_sector_links`); with the rest rule (a record at rest sits on a pure time step; those exist only at the first generation, `ParticleAction.MassHop.time_steps_first_generation`, `rest_on_time_steps`) and the family ladder (a family's generations need distinct levels by Reversible Encoding, `ParticleConstants.MassHop.distinct_levels`; Economy takes the least such levels, `ladder_least`) the patterns give leptons and down quarks 0, 1, 2 and up quarks 0, 2, 3 (`ParticleAction.MassHop.down_pattern`, `up_pattern`, `ParticleConstants.MassHop.declared_tier_sets`). The tier-1 coefficient is A's fresh count sigma per held event (`RegulationForcing.lepton_row`). A has no fresh tier-2 coordinate (`TierTwoGap.A_has_no_fresh_two`) but keeps its line (`Localization.line_inside_area`); the tier-2 area is C's carried subsystem: carried area (Delta^2 per valid return: chi for tau, `ParticleConstants.MassHop.held_return_counts`), Governor suppression of self-aliasing (`Localization.carried_suppression`), coordinated returns D (`ParticleConstants.MassHop.third_return_coordination`) and carried legs Delta a/(1-a). The hop data is the same on all ten aligned clock placements up to glue-key labels (`tools/mass_hop_placements.py`); each is the certified placement moved by a word of clock-silent reflections, which keeps every clock reading (`ClockSymmetry.moveBy_preserves_clockReading`, `moved_placements_aligned`, `moved_placements_distinct`). The neutrino link ends on the map-invisible channel, so the charged interface gives nu no ladder (`ParticleAction.MassHop.neutrino_link_unread`).

`RegulationForcing.forced_fresh_bounded` needs eligible-displacement coverage only through
its target tier. The full-admission `forced_fresh` is its specialization, with the same fresh
set and no duplicated forcing proof. Finite composite instances use the bounded theorem;
physical admission remains separate from support typing (HadronAction `ClosedHold`).

`GenerationSharesCone` is a row premise (shared-cone floor), not a coefficient premise.

### Generations

The canonical upstream type has three keys (`E8Substrate.Generation.card`).
ParticleSubstrate `GenerationClock` supplies their clock geometry. `silent_tier_square` gives silent-root counts 0, 2, 8 = 2 n^2 at the
reordered keys (observation only). These silent roots are the in-phase lepton mass hops
(`ParticleAction.MassHop.in_phase_hops`); the hop key is the generation key (`ParticleAction.MassHop.hop_key`). The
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
| u | 0 | colour cone D at rest (one closing time step, `ParticleAction.MassHop.rest_on_time_steps`) | colour record | none at tier 0 | `row_u`; ms/mu = 42.757 (`sOverU_value`; data about 42.9) |
| d | 0 | the closure 2 pi chi (runs every boundary stream, `LightPair.down_runs_every_stream`) less u's cone D, booked by u (Rule 1) | colour record | none at tier 0 | `row_d`, `downRow`; ms/mud = 27.220 (`s_over_mud`; FLAG 27.23(10)), mu/md = 0.4669 (`u_over_d`), ms/md = 19.965 (`s_over_d`). Rests on `CoveringAtRest` (runner includes, owner saves) and `BoundaryHolonomyOwnsPath`; Common boundary clock reduced to cited readings (SCOPE) |
| nu | none | no ladder (read at the map-invisible right partner) | none (colour singlet) | none (`neutrino_link_unread`) | No selected provision. See [Neutral record](#neutral-record) |

Comparison scales (`ReadoutScale`): charged leptons and t on shell (t because colour never reads it,
`TopReading`); colour rows (u, d, s, c, b) only as ratios at one common scale, the part that persists.

### Decays

Lepton decays are in ParticleTransitions, which reads these rows.

### Exports

Sources of the unit (`UnitSources`): the electron's row, the unit taken from higher rows, one repair, one event, the electron unit of time and the light and heavy difference of the walk are six entries. `difference_is_hop`: the last one is the strength of the wall hop. `not_the_row`: it holds for every coin, and the row as a gap needs a coin. `heavy_is_no_reference`: the heavy state is not the reference. A second occupied state would change the electron's bill to `1 + q` (`second_state_bill`).

Rows to records (`RowRecord`): at the physical tick one mode record holds at most `pi Delta` (about 135) electron masses (E8Action `ModeRecord.single_line_iff`), so a row needs `lines m = ceil(m/(pi Delta))` lines: e 1, mu 2, tau 26 (`electron_lines`, `muon_lines`, `tau_lines`). The electron is one line: its light record with the row as light mass has all six pillars at the physical tick (`electron_record_six_pillars`). The muon is a composite of its coordinate lines (`muonComposite`): its provision `sigma Delta` is `Delta` events on each of five coordinates, one line each (a phase of `1` per tick); the row's toll and margin are the interface overhead, under `1/100` per tick (`muonBinding_lt`); with a coherent binding its lines, binding and interface hold with no cells of its own (`muon_binding_holds`); whether it persists is its whole's question (`muon_persists_iff`), unlike the nucleon (Hadrons `nucleon_binding_capacity`). The general row composite (`linesComposite`, `lines_binding_holds`): lines at the physical tick, each within `beta <= pi`, with an overhead at most `(n + 1)(pi - beta)`, hold with no cells of their own. The tau: the carried suppression leaves its two area coordinates less `sigma Delta`, thirteen lines each, `26` lines (the minimum, `tau_lines`); overhead (two tolls and margin) under `1/100` per tick (`tauBinding_lt`); `tau_binding_holds`, `tau_persists_iff` (persists iff its whole does; it decays).

Leptonic screening (`LeptonScreening`): the W and Z read the electric coupling at their own mass, screened by the lighter charged records. From the lepton rows, the substrate's `alpha` and the tree Z, `deltaAlphaE8` lies in `0.0312 .. 0.0315` (`deltaAlphaE8_bounds`; standard leptonic value `0.0315`): the leptonic part of `Delta r` in E8Constants `WZOnShell`.

`Values` exports the lepton rows and their certified enclosures (`RowTemplate.rowBounds`, `row_bounds`) and the scale-free colour ratios `bOverS`, `cOverS`, `bOverC` (54.028, 11.795, 4.580; lattice 53.93(12), 11.766(30), 4.577(8)). `tools/e8p` renders them.

### Errors found and fixed

| Error | What went wrong | Fix |
| --- | --- | --- |
| Wrong owner | Boundary terms were built with A's tier rule | Moved to C (`BoundaryInterface`) |
| Double duty | chi was both C's boundary and A's tier-2 increment | A keeps no tier-2 coordinate (`TierTwoGap`); tau's area is C's carried subsystem (`ParticleConstants.MassHop.third_area`) |
| Wrong pillar | tau's line term was sought in Toll, which only adds | Moved to the carried subsystem's Governor (`Localization.carried_suppression`) |
| Double count | Unit billed for isolated rows only; Margin added on top of the electron floor | `UnitSubsumption` |

The meanings of 2: dim S^2 (reference credit), chi(S^2)
(holonomy), two orientations (Toll boundary legs; the two carried copies of the
tau area), chi(S^0) (tier-2 slice ends, a retired A-side candidate).


## Neutral record

[NeutralCarriers](../ParticleAction/NeutralCarriers.lean) owns the endpoint,
offsets, silent routes and relay tests. [NeutralRows](NeutralRows.lean)
uses those results for the gain bound and conditional price.

A neutral record has no charged reader: the static neutral endpoint is the locked
singlet (`ParticleAction.MassHop.neutrino_unread_by_all`, `ParticleAction.NeutralCarriers.endpoint`, `occupied_zero`,
`gauge_fixed`). The first-order link is zero (`LockedChannel.locked_channel_decouples`).
The reference ν₁ is repaired exactly every refresh, so it is massless
(`ClockSites.gauge_stream_repair`, `VevEvent.time_never_fires`). ν₂ and ν₃ are read on the
active bank. Each is one system with three PM-3 subsystems.

| Subsystem | What it supplies | Result | Status |
| --- | --- | --- | --- |
| Bν Reversible Encoding | Internal offset and linear correction gain | Offsets 0, −1, −3 steps (`internal_readings`, `relative_steps`). With one turn per period and tolerance π, gains 2/43 and 6/43 (`neutral_map`, `E8Substrate.ClockScale.clock_character`, `SectorMargin.cheapest_record`) | Done |
| Aν Capacity Partitioning | Claims per record | The read transport must be clock-silent. Shortest silent routes: 0, 1, 2 moves; ν₂ by U, ν₃ by U then the clock root cu (`silent_inventory`, `silent_minimum`, `silent_paths`). A non-silent single move exists (`direct_moving_path`) | Open: U crosses no node, K (class 2, promotion) crosses one (`offset_carriers`, `NodeBoundary.legs_values`) |
| Cν Impedance Matching | Common transmitted fraction | The literal locked three-link cycle has zero amplitude (`internal_cycle`, `locked_cycle`). An active relay can cycle the active packets with the existing companion (`relay_pack`, `relay_needs_tag`, `relay_turn`) | Open: waits for the transmission subsystem (ParticleSubstrate TODO) |

**Interior and price.** `NeutralCarriers.neutral_wall_iff` places the neutral
channel on the coupled wall exactly under the outer-wall lock. This is a
vacuum-kernel screen, distinct from the sterile amplitude lock. Every
generation passes the same wall test there. A class-2 transfer starts
inside and ends outside (`coupled_promotion`). A record's starting wall
cannot price its comparison. The maintained live field has no readout
distinguishing the two offsets (`repaired_live_cannot_read`).

**Neutral comparison drive** is the remaining interface identification.
Specify the local read of incoming or retained information, the registered
work and the incident load, if any, at K. The absence of a charged row
reader supplies none of these. `NodeLaws.reference_drive_free` shows why
the impedance coefficient alone is insufficient. Counting each shortest
silent move at unit toll gives A = (0,1,2) conditionally. For a common
upstream factor C, a local read gives C₂ = C₃ = C. Requiring one extra
independent calibrated through success gives C₂ = C and C₃ = αC.
An expected retry cost would require a separate repeat-until-success law.
The PMNS transfer chart and `NodeElimination.one_leg` are unchanged.

**Assembly.** `linear_assembly`: m_g = C·A_g·2|r_g|/43 at one unit of elapsed time
(`RowTemplate.row` with no held tier, `unheld`). With common C, m₃/m₂ = 3·A₃/A₂. If A = 1, 2,
the ratio is 6. No neutral mass is exported.

**Address facts (Aν).** One sector per non-reference pair leaves 20 reachable services per
pair and 12 common (`residual_reach`). Exact lepton-label matching claims none of the 12
(`no_vector_claim`). U has one off-axis vector address per sector, K has none
(`offset_service`). The transported index also has a charged address (`charged_address`).

**Clock tests (Cν).** An operator that commutes with the active drift is diagonal
(`drift_commutant`). Only two directed companion index pairs balance an internal shift, and
neither keeps the signed index (`paired_matches`). With spacetime parts included, the ν₃–ν₁
edge has no silent match (`whole_edge_separated`).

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
| Colour Protocol | A moving colour record carries its covering in its line (s, c, b book none); a colour pair at rest books it | `CoveringAtRest` |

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
| Up shift from a conjugate-link orientation flip | The two isospin links are antipodal (`ParticleAction.MassHop.isospin_links_antipodal`), orientation reversal is PM-1's invisible symmetry, and relative to the vacuum link it is the e/d link that is reversed, not u | `MassHop`, `E8Constants.LinkMass.link_charge_one` |
| A-side tier-2 area from complete endpoint comparisons on cone slices (`TierTwoRegulation`, `SliceBoundary`, `NerveReading`) and its midpoint line price | A has no fresh tier-2 coordinate and the walk is generation-blind; the tier-2 area comes from carried mass-link round trips | `TierTwoGap.A_has_no_fresh_two`, `ParticleConstants.MassHop.refresh_pricing`; modules deleted, git history |
| Top saturation from hop-leg reserve (short forward leg of the up third generation) | The left-right hop is the record's internal step, not Rule 3's bulk-to-boundary interface, so its legs carry no reserve meaning | `MassHop`; PM-3 System 5 |
| Hop lag statistics alone as the tier | Index 1 is a point (rest packet), but indices 0 and 2 scale alike (about Delta by final separation, Delta^2/2 by swept region) under both Economy and uniform branches. Nested repair also fails: the return half-step of a hop reads the negative, so an out-of-phase hop is always undone by the return and failures never nest | `ParticleAction.MassHop.rest_packet_iff`, `in_phase_per_packet` |
| State-flag billing of neutral comparisons (per-tick flag (1−cos θ)/2 as cost, return-visit bills, clock-residue ties, packet subdivision) | The library prices correction linearly at tolerance π (`MinimumMargin.correctionCost`); the flag is a read, not a cost. Per-tick firing gives a scale about 10⁸ too large | Removed from `NeutralRows` 2026-12-18, git history |
| Charged branch tests on the neutral sign (`lepton_pattern` test, reciprocal depth legs, one-wall ray, diagonal-flip Schur profile) | No charged interface reads the neutral record; the tests assign no address or price | Removed from `NeutralRows` 2026-12-18, git history |
| Kinetic neutral models (Wilson walk, axial two-wall restriction) and lepton-transfer floor bookings as the neutral mass source | They supply no generation-dependent rest term; a transfer booking has no splitting information | `NeutralMotion`, `NeutralAxial`, ParticleTransfer `LeptonBooking.no_split` |


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Generation masses: the Tier Ladder (`RowTemplate`, `MassHop`); mass-operator structure for mixing (`GenerationDiagonal`) | GenerationKeys; ParticleSubstrate clock/typed walk; ParticleAction placement | `Values` exports to e8p; ParticleTransfer uses `GenerationDiagonal` for mixing | Check the switches (`lepton_switches`) and the pillar terms here. |

**Light pair clock.** `LightPair.pair_clock` works for either direction naming and every colour. A fixed u singleton leaves its set on the first refresh. Tracking parity instead keeps u inside the d boundary. Under Common boundary clock (SCOPE), the runner uses π of the boundary's 2π per refresh, with 4π for the boundary over the two-refresh return. Containment alone does not establish shared physical service.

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

