# ParticleTransfer

ParticleTransfer is the Transfer slot of the Particle level: how a particle record's information
crosses from one generation to another on the automaton. Flavor (the CKM and PMNS matrices) is the
Standard Model's readout of these transfers; it is the last section group below. Masses are
ParticleConstants rows; this library defines none.

## What a transfer is

- A particle record is a packet of three class slots, read from the placed E8 channels
  (ParticleAction `Transfer.ActiveAddress.bank_class`):

  | Family | Active | Static (companion) | Omitted (reference) |
  | --- | --- | --- | --- |
  | First | 2 | 1 | 0 |
  | Second | 1 | 0 | 2 |
  | Third | 0 | 2 | 1 |

- A transfer changes a record from one generation's packet to another's. It is information
  transfer across the boundary between generation tiers (Paper V;
  `PersistenceMechanics.InformationTransfer`).
- The charged current moves the active slot only, and it is the same for every generation
  (ParticleAction `PacketCurrent`). A transfer moves the whole packet: a one-step cyclic shift of
  all three classes. Moving the active slot alone gives an invalid packet (`first_pair`,
  `completion`).
- The transfer passes the node. Each passage fixes one reference class and is a 1 ⊕ U(2) block
  (ParticleAction `NodeLaws.one_class_node`).
- The two paths of a transfer interfere only if the companion returns before any irreversible
  read. A local, reversible return gives a common record (ParticleAction `Transfer.FirstTransfer`).
- The E8 lemmas that move information between nodes (node elimination, reference routes, wall hop
  phase, rates) are E8Transfer.

## The nine transfers

Rows are outgoing u,c,t and columns incoming d,s,b. The step is **outgoing minus
incoming active class** modulo three (the former table used the opposite sign).
Use C for conduction, P for promotion and J for jump, written in acting order.
Take one coherent visit each with common residuals, real positive stays A,B,H
respectively and forward amplitudes a,b,jū. The reverse amplitudes are −a,−b,−ju
in the determinant-one convention of CKM.rot12, rot23, rot13. Each stay is the
positive square root of one minus the corresponding change weight. These local
blocks satisfy OneClassNode. Its general U(2) conclusion alone fixes neither this
phase convention across passages nor the visits. The whole only reads their output.

**CJP path sums before outlet loss.** Each term follows an intermediate packet
through the three local blocks. Products include stays, with untouched packets
contributing 1. The last column gives the status within this conditional model.

| Entry | Step | Route | Complex amplitude | Status |
|---|---|---|---|---|
| us | +1 | C then J stay | aH | conditional on coherent return interface |
| cd | −1 | reverse C or reverse J then P | −aB − Abju | interference |
| cb | +1 | J stay then P | Hb | conditional on signed promotion return |
| ts | −1 | reverse P or C then reverse J | −Ab − aBju | interference |
| ub | −1 | J alone | jū | bare series path |
| td | +1 | reverse C then reverse P or reverse J | ab − ABju | interference |
| ud | 0 | C and J stays | AH | product |
| cs | 0 | C and P stays or C then reverse J then P | AB − abju | loop interference |
| tb | 0 | J and P stays | HB | product |

The aperture reading sets a = π/14, the series reading j = 1/(2Z+π).
Writing p = (π+χ)/(Z−Dπ), CKM sets b = p/H. Reading p as a local
transition instead gives cb = Hp. Thus us is not exactly a and using p
at the output is a separate premise. With u = exp(iδ), Re u = j/(ap)
under the bare removal booking, this table agrees exactly with CKM.ckm
by ckm_eq_product. Conjugation reverses all phases. The E8 series
elimination fixes a path admittance given legs and boundary. Local hop
quarter-turn cancellation does not fix the loop phase.

**Order test.** Grant forward composition (C before P) and hold local
blocks fixed. QuarkPaths.jump_paths gives the other two possibilities.
Here t−du is td, with t the two-step and d the filtered jump magnitude.

| Word | ub | t | d | Exact final-path removal would require Re u |
|---|---|---|---|---|
| JCP | Ajū | Hab | Bj | Bj/(Hab) |
| CJP | jū | ab | ABj | ABj/(ab) |
| CPJ | Bjū | Hab | Aj | Aj/(Hab) |

For 0 < A,B < 1 and j positive, only CJP transmits the full series
amplitude to ub (filtered). Requiring this selects the written order,
but identifying an isolated admittance with that output is extra.
The other words preserve the same local route magnitudes and unitarity.

**Removal test.** EventTransfer.removal_corner books a subset at the
bare event. Extending the same subtraction to the two actual td paths
would require |t−du|² = t²−d². The difference is 2d(d−t Re u).
In every row d < j and t ≥ ap since Hb = p and H ≤ 1. Hence
the certified phase gives strictly less than the final-path subtraction
(QuarkPaths.residual, strict_residual). Only the final-path booking adds up
in the finished matrix (bare_not_exact, exactCorner_adds_up), and it is the
triangle with α = 90° exactly (right_angle_iff). This rules out imposing both
bookings simultaneously on these paths. It leaves the bare theorem intact.

**Outlet test.** tools/quark_paths_test.py multiplies the local blocks for
all six orders and checks both Grams symbolically. Both are I, so route
composition loses zero. For a joint isometry with visible block V and
outlet L, V†V = I − L†L. Booking the reference deficit 1/172 as total
loss and conditioning on equivalent spatial events gives 1/516 per outlet
(DressingEvent). Orthogonal equal input records as in DressingChannels.W
then give both visible Grams (515/516)I. Equal totals alone fail even
with equal input losses. The test compares L = I/√516 with the all-ones
matrix divided by √1548. Both have identical row and column weights,
but the latter has rank one. Its Gram has largest eigenvalue 1/172,
so a complementary visible contraction exists. Closure on a scalar
outlet in DressingInheritance already assumes multiplicative action
and the squared modulus. No certified reading changes.

The lepton use of this nine-entry table is in [Leptons](#leptons).

## Routes

| Mode (`InformationTransfer`) | Quark route | E8 lemmas (E8Transfer and below) | ParticleTransfer modules |
| --- | --- | --- | --- |
| Conduction | in-cycle, avoids the reference | `ReferenceRouting.direct_iff` | `HalfTurnAperture`, ParticleAction `Transfer.HalfTurnMixing`, `ConductionRule` |
| Promotion | through the reference wall | `NodeElimination.one_leg`, `two_legs`; E8Action `NodeAmplitude` | `PromotionPath`, `LinkFlux` |
| Jump | the other wall, legs in series | `NodeElimination.eliminate_node`; E8Action `KronReduction` | `VubSeriesPath`, `KronSeries`, `TransferAmplitude` |
| Phase | interference at the removal corner | `WallHopPhase.quarter_turns_cancel` | `EventTransfer`, `CPPhases` |

ParticleAction `NodeBoundary.mode` assigns the modes to the three classes (0 conduction,
2 promotion, 1 jump). The lepton chart follows conditionally below.

**Refresh booking.** On the chart omitting class 2, `HalfTurnAperture.refresh_shares`
reads the same class-1 eight alongside six unbooked vectors for quarks or two booked
vectors for leptons. Equal sharing gives π/14 and π/10. Only the first channel set
is the residual per sector. The lepton share still needs a whole-jump interpretation.

**Clock orientation.** Holding the same odd refresh, successor and booking fixed,
`ReferenceFlavor.reverse_branch` still allows conjugating either phase. The booking
and class counts do not depend on phase. A rule coupling the directed successor to
a signed quartet comparison is missing.

**Conduction.** On the chart omitting 2, `refresh_shares` counts 6+8 quark channels per bank. In every refresh `two_scans` orders all 28 unbooked active slots into two consecutive groups of 14, skipping reference visits and idle slots. This tests capacity without allocating the three spare addresses or prescribing carrier order. `colour_return` gives a coherent realization with inverse colour transport and no path tag. Its scalar product is arbitrary. With a required runner and solo passage iff singlet, `axis_screen` and `least_passages` select two for quarks once that return is available. The return uses the runner's half-turn interface: it changes no label, so it is in-cycle boundary conduction (`NodeBoundary.mode_continuous_iff`, `in_cycle_is_boundary_conduction`), and a node has one boundary (`DerivedParameters.boundary_sphere`). `HandoffAdmittance.closure_one_price` applies within each label set. By `equal_weight_iff` a uniform return matches the runner exactly when its squared weights also sum to π. Then `coherent_passages` gives G² and hence magnitude G = π/14 for s12. The CKM product adds the c13 factor for |Vus|.

**Promotion coverage.** `LightPair.pair_runs_closure`, `closed_stream_bill` and `BoundaryInterface.streams_price` give both streams at π each per refresh. The double cover counts two successive refreshes. `tracked_direction` preserves each decoded temporal sign through reversal. `RequirementRows` locates time on the lepton axis. `RecordLabels.light_wall_type` and `lepton_channels` label the banks, with both signs serviced on both banks each refresh (`ClockSites.scheduled_repairs`).

`PromotionPath.cover_booking_iff` shows that the projected keys equal the booking exactly when each sign changes banks between traversals. With a bijection B from raw directions to banks, `direction_booking` gives exact label coverage in either numbering. For sign b the first refresh reaches B(e b) and misses B(!(e b)). The next refresh exchanges them. If the two traversals instead repeat a bank, `missing_cover_key` identifies the absent opposite bank for every repeated sign. Neither `promotion_keys` nor Rule 1 supplies that projection. `BoundaryCredits.shared_credit` and `credit_independent_of_chart` value two shared data independently of chart. They do not identify two successive visits with the same work in one refresh. Given that reuse, `signed_credit_iff` and `selected_return` give full credit and unit width under PM Selection. The local ratio remains (π+χ)/(Z−Dπ).

**One refresh, two runners.** The timing gap reads the second index of `coverJobs` as a later refresh, which is the bill of one runner. The reference is the lepton doublet: its two signs are two runners. Per refresh each mode runs one traversal of each stream (`BoundaryInterface`, "The boundary as the wall walk's two streams": one mode occupies both streams; `refresh_is_orientation_reversal`), so the doublet makes four stream executions in one refresh, the covering 2πχ = πD, exactly as the light pair's two runners carry 2πχ in one refresh (`LightPair.pair_runs_closure`). The second index is therefore the stream within the refresh. These four executions and the four booked visits both service the reference's record in the same refresh (its owned boundary, `BoundaryHolonomyOwnsPath`). Two disjoint sets would refresh the same resource twice, which costs strictly more (`RefreshSchedule.strict_if_extra`), so the selected execution makes them the same four. Any bijection of streams to banks then gives `coverJobs = axisBooking` (`direction_booking`, either numbering), and `signed_credit_iff` with `selected_return` gives full credit and unit width. Signed promotion return is reduced to cited readings.

**Jump boundary.** `VubSeriesPath.through_current` eliminates both internal potentials. The current is 1/(2Z+πw), so unit width is necessary and sufficient for the existing jump value. `least_strip` selects one cell; the Jump strip row in SCOPE reduces its inputs to cited readings. Counting two legs alone leaves both width and possible bypasses unresolved.

## Leptons

**Which address is compared?** In charged family order the placed indices
are (1,0,2). The active, static and omitted triples are (2,1,0), (1,0,2)
and (0,2,1). `ActiveAddress.bank_class` is identical for leptons and quarks.
The two retained coordinates determine the omitted one by
`GenerationHistory.third` (`LeptonRoutes.packet`). A vacancy does not
change that coordinate identity or select the observable. In particular
`PacketCurrent.vacancy_invisible` does not move a weak vertex to another chart.

For a pair the common class is the third class of its two addresses
(`TransferGraph.ends`). Translating both by s translates the common
class by s and preserves incidence orientation (`LeptonRoutes.cyclic`).
Taking s = 0,1,2 from the active chart gives the following exact test.

| Packet reading | 12 | 13 | 23 |
|---|---|---|---|
| Active | conduction | jump | promotion |
| Omitted | jump | promotion | conduction |
| Static | promotion | conduction | jump |

**One-leg premise.** If each 13 spatial contribution crosses exactly
one NodeBoundary leg and all pairs read the same packet slot, the omitted
chart is forced (`one_leg_chart`). The 23 direct route selects the same
chart independently. This gives the one-step shift relative to quarks.
Counting three spatial axes alone does not establish a leg count. The leg
count comes from the reference: its axis is the lepton axis (`ReferenceAxis`), so a
lepton-axis state is one leg from the reference node (`NodeElimination.one_leg`). The premise
is therefore a cited reading (SCOPE, Lepton 13), and the omitted chart is forced.

| Pair | Omitted route | Local squared sine | Named physical identification |
|---|---|---|---|
| 12 | class 1, jump, two legs | π/10 | The complete jump has total conductance π |
| 13 | class 2, promotion, one leg | 3/Z | Three parallel one-leg contributions each carry weight 1/Z |
| 23 | class 0, conduction | (1+π/21)/2 | The μ excess is one positive half-turn in mean label units |

**12.** `HalfTurnAperture.lepton_share` evaluates a unit-length
aperture with 2 axis and 8 spinor channels. Its statement contains no
pair or route. Equal permutation pricing and a total π give π/10.
Applying in-cycle conduction literally to 12 selects the active chart,
incompatible with one-leg 13. On the omitted chart the sharing law
needs the jump identification above. Two independent payments of
that probability would give (π/10)² instead (`solar_twice`). This is excluded: both legs
service the one 12 record in one refresh, and a second payment is a repeat entry
(`RefreshSchedule.strict_if_extra`).
`LeptonRoutes.solar_current_iff` reduces the identification to the total two-port conductance of the jump. Under Closure the share is π/10 exactly when the aggregate current is π times the population difference. The order-48 axis stabilizer inside the order-384 group preserves the axis distinction. It supplies no total. PM-5 gives the lepton an owned boundary (`BoundaryInterface.path_is_one_stream`). The omitted jump has two legs, so the continuous-mode argument of `HalfTurnAperture.in_cycle_share` does not apply. `strip_witness` realizes the unit-width drops of `VubSeriesPath.through_current` at a single port for any Z ≥ 1, including the vacuum index (`CKM.ai_bounds`). Even ten copies give less than π. This tests the port equations alone. Neither `NodeElimination.two_legs` nor `HandoffAdmittance.through_eq_conductance` selects the aggregate current.

**13 and registration.** `reactor_event_outlets` conditions on an event
with zero time rate and equivalent spatial axes. The count is three.
`ConductionRule.parallel_three` adds the conductances. Under SCOPE only
the escaping branch registers. The surviving transfer uses coherent
amplitudes with squared moduli given by the lepton rule. A probability
readout does not imply a path record. An independent distinguishing
record on each leg would remove the positive cross term (≈ 0.022376) required for the first
column (`LeptonRoutes.interference`). A common record cannot select a chart.

**23 and phase.** `ReferenceRestoration.unique_decomposition` identifies the three parts of the intrinsic load. For a first-order hop with the parent already holding both boundary units, `LeptonAction.residual_service` uses `RegulatoryLabels.restores_iff` to identify exactly `LeadingMultiplicity.channelLabels` and `wireLabels` (16 packet channels and five generator wires). These are restoration labels. Their count alone supplies no strength law. `CarrierActions.same_axis_iff` concerns carrier signs, not the generation ordering. Reindexing channels by the weak sign exchange and permuting wires leaves the sum invariant (`exchange_total`).

Write q = (Wμ+Wτ)/(2·21). At fixed total any excess on μ is a deficit on τ. `oriented_excess_iff` shows that one signed excess +πq on μ suffices and is necessary for `PMNSGeometry.atmospheric_role_form`. The full proposed readout distinguishes
the exchanged rows. For Dᵢ = |Uμᵢ|² − |Uτᵢ|², `LeptonRoutes.contrast` gives
(D₁,D₂,D₃) = (0,−d,d), d = (π/21)(1−3/Z) > 0. The reference alone is
exchange-invariant. Balancing the third column would erase the 23 strain.
The strain has a derived source of asymmetry: on the omitted chart the μ address starts
inside the reference's interior and the τ address does not (`LeptonRoutes.atmospheric_wall`).
The reference wall is derived, so the two rows are not equivalent with respect to the reference.
Size and direction follow. On the omitted chart 23 is class-0 conduction, PM-4 boundary
conduction, and across the unit boundary it conducts the half-turn measure π
(`LeptonAction.half_turn_conductance`). Each row holds the 21 residual labels at mean strength q.
Moving π·q from one row to the other gives (1+π/21)/2 exactly (`conducted_offset`). Class 0 is
the reference's own cycle, so the reference owns the path (`BoundaryHolonomyOwnsPath`). Its
record couples only to its own wall, where μ sits. So μ gains.

The reference neutral is massless: the reference is repaired exactly every refresh, so it gains
no phase, while the other two neutral states are outside that repair (ParticleConstants, Neutrino rows). So it is the lightest
state; column three is excluded, so the ordering is normal and it is ν₁. Its μ–τ balance fixes the cosine by
`ReferenceFlavor.column1_difference`. At the exact geometric index the resulting
cos δ ≈ 0.329509, sin δ ≈ −0.944152, δ ≈ 289.239° and J ≈ −0.031356.
Conjugation preserves every weight and reverses J. The chart translation
is a cycle, whereas `LinkFlux.reference_omitted_exchange_reverses_orientation`
uses a transposition, so the charts do not give the sign contrast. The readout does.
The charged vertex is one generation-universal T₊ (`FlavorCurrent.upstream_raising`), read
in the mass basis as `mixing Uupper Ulower` (`charged_in_mass_basis`). The lepton upper member
is the neutrino (`ParticleAction.MassHop.isospin_links_antipodal`), so the lepton vertex is
Uνᴴ Ue. The printed PMNS matrix Ueᴴ Uν is its adjoint, which reverses J
(`FlavorCurrent.lepton_readout_reverses`). CKM reads the vertex itself. So the positive quark
sign (the wall-naming convention) gives the negative lepton sine. `LeptonAction.removal_excluded` rules out
the quark corner on these inputs, with d/(kab) ≈ 1.068.

**The nine transfers.** The table above for quark path sums also gives
all nine proposed lepton entries after replacing a,b,j by PMNS.sine
at indices 0,1,2, A,B,H by the corresponding cosines and u by PMNS.phase.
Relabel C,J,P there as jump, promotion, conduction respectively. The
acting pair order 12,13,23 is unchanged (`LeptonRoutes.ordered`).
The first column satisfies |Uμ1|² = |Uτ1|² ≈ 0.16459. The second has
|Uμ2|² ≈ 0.2732 and |Uτ2|² ≈ 0.4195. As before, |Ue2|² = (π/10)(1−3/Z). This is an ordered completion.
`tools/lepton_routes_test.py` checks all orders. Only JPC leaves the
13 amplitude symbolically bare. Reusing quark class order CJP gives
B j ū + H a b instead. Neither chronology follows from the chart.
The route weights precede mass labels. Physical columns need a neutral
eigenbasis and a nondegenerate spectrum to distinguish all three.

**Neutral price test.** Let U be the proposed PMNS map from neutral
columns to charged rows. If U† diag(w) U = diag(m), unitarity gives
(wᵢ−mⱼ)Uᵢⱼ = 0 (`LeptonBooking.common_price`). Every entry is nonzero,
so all six prices coincide (`no_split`). This even rules out distinct
diagonal prices on charged rows as a coherent source of a split operator
in these columns. Taking only the diagonal of the returned matrix would
discard coherences and require another physical operation. Conversely
`same_routes` allows arbitrary supplied neutral energies with the same
route matrix. These are identifiability tests, with no new mass definition.

**Branch test for both sectors.** `ReferenceFlavor.reverse_branch` preserves every entry weight and phase cosine while reversing J. Conjugation works independently in each sector. With a = V₀₀V₁₁ and b = V₀₁V₁₀, `oriented_ports` gives ‖a+i b‖² − ‖a−i b‖² = 4J. The column-one balance fixes only the cosine. With the quark wall naming fixed, the adjoint lepton readout selects negative J. No separate quartet-port ordering is needed.

## Flavor readout

Flavor is a generation-label change in a charged-current event between entries of the
[ParticleAction catalogue](../ParticleAction/OVERVIEW.md#catalogue), read as the CKM (quarks) and
PMNS (leptons) matrices. The matrix is the unitary completion of the route amplitudes, ordered
inside the event (`CKM.ckm_eq_product`); its phase is the event's one holonomy (`EventTransfer`).
The passage count reads a route's conductance as an amplitude for a coloured record and a
probability for a lepton (`ConductionRule.readout`, `HadronAction.EventPassages`). The CKM
factors `rot23`, `rot13`, `rot12` satisfy the one-reference node law with reference classes 0, 1, 2.

A charged current is a transition between records (`PersistenceMechanics.Execution.TransitionExecution`,
`CompositeTransition`; ParticleTransitions `MuonTransition`). Key-zero root steps preserve
generation; nonzero glue steps change it (`FootprintNoGo.generation_preserved_iff`). No rarity or
decay rate follows from that distinction.

D = proved mathematics under the displayed hypotheses. P = supplied formula, identification or
application input. O = missing physical construction. A D identity can evaluate a P formula. It
need not derive that formula. [SCOPE](../../SCOPE.md#named-premises) owns the premises;
[TODO](TODO.md) lists open work.

## Module map (2026-12-08)

| Group | Status | Modules |
| --- | --- | --- |
| A. Comparison formulas and certified values | D bounds on P formulas; read by `Values` and e8p | `CKM`, `CPPhases`, `ParticleAction.Transfer.FlavorConstants`, `FlavorInvariants`, `Wolfenstein`, `WolfensteinBar`, `WolfensteinOctant`, `TriangleAngles`, `TriangleGamma`, `UnitarityTriangle`, `JarlskogReview`, `Downstream`, `PMNS`, `PMNSIntervals`, `PMNSGeometry`, `GoldenGeometry`, `SixHundredCell`, `Mixing`, `CabibboDressing`, `CKMDressing`, `DressingChannels`, `DressingEvent`, `DressingInheritance`, `CKMClosure`, `FalsifiablePredictions`, `Values` |
| B. The charged-current event | D label and current identities; the native event (amplitude, firing, completion) is O | `EventTransfer`, `FlavorTransition`, `ParticleAction.Transfer.InCycleEvent`, `OrientationDoublet`, `ParticleAction.Transfer.RefreshLabel`, `ParticleAction.Transfer.GenerationCurrent`, `GenerationWeak`, `TransferGraph`, `ParticleAction.Transfer.ExchangeConventions`, `ParticleAction.Transfer.ExchangeChirality`, `FlavorCurrent`, `NativeFlavorCurrent`, `WeakCurrentBridge`, `NativeMassBasis`, `InclusiveWidth` |
| C. Node amplitudes and mixing networks | D network identities and no-go results; physical vertex identification O | `TransferAmplitude`, `VubSeriesPath`, `PromotionPath`, `KronSeries`, `LinkKronComparison`, `LinkFlux`, `NodeHopPhase`, `SubstrateLink`, `ThirdGenerationMixing`, `HalfTurnAperture`, `ParticleAction.Transfer.HalfTurnMixing`, `ConductionRule`, `ParticleAction.Transfer.Theta23Wall`, `ParticleAction.Transfer.GenerationLink`, `GenerationBreaking`, `ParticleAction.Transfer.TickPlacement` (its lepton-axis reading is withdrawn; the carrier counts stand) |
| D. Selection and sector frames | D selection tests for supplied costs and spectra; the physical frames O | `ReferenceSelection`, `ReferenceFlavor`, `ReferenceSpectrum`, `NativeReferenceFreedom`, `RelativeFrameCost`, `SelectionSymmetry`, `LabelOrderComparison`, `ParticleAction.Transfer.LabelResponseSelection`, `LabelStationarity`, `ParticleAction.Transfer.SpectralVariance`, `SpectralGapOrder`, `ChordBranch`, `MassMixing`, `NativeFlavorPropagation`, `LightFlavorPreparation`, `TransferWorkLaw`, `TransferAmount`, `ParticleTransitions.Transfer.TransitionSelection`, `GenerationPersistence`, `FlavorCoherence` |
| E. Reference-safe restoration and neutrino mass terms | D repair ledgers and mass-term bookkeeping | `ReferenceSafeRestoration`, `AllRootRestoration`, `RootRepairSelection`, `RestorationBudget`, `LeptonAxisRestriction`, `ParticleAction.Transfer.MassTermLaw` |
| F. Retired (deleted 2026-12-08, git history) | self-declared retired or legacy; nothing imported them | `TransferGenerator` (excluded route), `ClockRatioIdentity` (legacy arithmetic), `CPQuarterTurn` (trial algebra; selected no phase) |

What finishes the library: the native event (B) as a E8Action `CompositeTransition` whose Map is the
source/target record overlap, the sector frames (D) on ParticleConstants rows, then each P formula in A re-derived
from them (TODO). ParticleConstants supplies the rows, the records (`RowRecord`) and the family order
(`ParticleAction.MassHop.ladder_order`).

## Coordinate map and exchanges

The indices below are library coordinates, not observed mass-ordered families.
`ParticleAction.Transfer.ExchangeConventions.indexTransport` packages the existing ParticleAction placement rule.
Its values are (2,0,1), certified by `TrialityWalk.placed_omission_unique` and
`placed_omission_table`. There is no second placement rule in ParticleTransfer.

| ParticleAction placed index | E8 key | Role | Omitted native class | Physical family |
| --- | --- | --- | --- | --- |
| 0 | (0,1) | clock | 2 | second |
| 1 | (1,0) | reference | 0 | first |
| 2 | (1,1) | neither | 1 | third |

`ParticleAction.Transfer.ExchangeConventions.omitted_key_table` certifies the inverse key table.
`TrialityWalk.key_index_table` certifies the ParticleAction index/key table. The family column is
the charged-lepton mass order from `ParticleAction.MassHop.ladder_order`: index 1
holds a point, index 0 a line, index 2 an area. It uses no ParticleTransfer reading.

| Canonical exchange | Omitted-class action | ParticleAction placed action | Key pair exchanged | Fixed key | Certificate |
| --- | --- | --- | --- | --- | --- |
| `rawClockOmittedExchange` | 0 with 1 | 1 with 2 | reference with neither | clock | `ParticleAction.Transfer.ExchangeConventions.raw_clock_transport` |
| `referenceOmittedExchange` | 1 with 2 | 0 with 2 | clock with neither | reference | `ParticleAction.Transfer.ExchangeConventions.reference_transport` |

The permutations are different (`exchanges_distinct`). The reference pair
is outside the raw clock orbit for both clock stabilizers
(`reference_not_raw_clock_orbit`). The reference-only internal stabilizer
in `GenerationBreaking` is not a symmetry of the full clock/reference
background. Keeping both rays fixes all keys
(`TrialityWalk.reference_ray_fixes_generations`). Closure alone therefore
does not supply the reference-cost invariance used below.

`ReferenceFlavor.reference_omitted_invariant_iff` gives v₁ = v₂ directly for the
invariant neutral reference. Its axis is fixed and its endpoint is gauge silent.
`LeptonRoutes.reference_exchange_mu_tau` identifies the two charged rows on the
omitted chart. `paper_on_rule` checks their equal norms in column one.
`ReferenceSelection.turn` fixes index 0 and rotates the two other columns.
This leaves the reference unchanged without fixing the complementary eigenvectors.

The family order comes from ParticleConstants rows (`ParticleAction.MassHop.ladder_order`), not from the keys: a bijection
alone does not select names (`coordinate_bijection_does_not_select_names`). Reference-label
arguments constrain geometry or a supplied matrix. Wall-gap order is not a mass order (masses are
ParticleConstants rows). The catalogue key cells remain O for the current/basis admission (the carry, above).

## Derived identities and e8p comparison rows

Main catalogue rows read the existing public `Values` facade. Comparison
leaves can also read the underlying candidate models directly. Data live in
[Experimental.lean](../../tools/e8p/E8PConstants/Experimental.lean), and row
names/provenance live in [Catalog.lean](../../tools/e8p/E8PConstants/Catalog.lean).

| Topic / e8p rows or diagnostic leaves | D result | P inputs and O physical link |
| --- | --- | --- |
| Cabibbo: `cabibbo`, `vud`; Vus tests in `FlavorPulls` | `CKM.ckm_unitary`, `CKM.ckm_eq_product`, `CKM.ckm_product_unitary`, `FlavorInvariants.s12_eq`; `ParticleAction.Transfer.HalfTurnMixing.quark_channels` counts 14; `HalfTurnAperture.in_cycle_share`. D: the event is the ordered product of three single-class unitaries, acting class 0, then 1, then 2. | D pi/14 from Closure (cited) and PM-4 interface-limited conduction (cited). P common half-turn interface for the coherent return. O native event amplitude, physical basis and any U = I comparison. |
| Node entries: `ckm_s13`, `ckm_s23`, `ckm_vcb` | `VubSeriesPath.vub_is_path`, `KronSeries.vub_is_kron`; `PromotionPath.vcb_eq` (a one-cell envelope over one leg with the covering `πD` saved, `covering_saved`; a lead); `TransferAmplitude` checks candidate path ratios. | D path admittance; `ConductionRule.readout_quark_13` reads it as the amplitude (P sector readout). P signed promotion return (`selected_return`) for Vcb; O asymmetric node-edge readout and completed event. |
| CKM J: `jarlskog` | `CKM.jarlskog_ckm`, `pm_jarlskog_matrix`; `Downstream.pmJ_pos`. | P four CKM formula inputs. A nonzero J of the supplied matrix is not a derived native CP source. |
| Separate geometric J: `jarlskog_geo` | `CKM.pm3J_bounds`, `papers_disagree`; `JarlskogReview.ratio_window`. | P separate geometric proposal. It differs from the matrix invariant; these are not two equal definitions of physical J. |
| Wolfenstein: `wolf_lambda`, `wolf_A`, `wolf_rho`, `wolf_eta` | `Wolfenstein` bounds; `WolfensteinBar.zbar_eq`, `rhoBar_bounds`, `etaBar_bounds`. | D coordinates of the same supplied CKM matrix. The rho/eta rows are barred; physical current/basis identification O. |
| CKM phase / triangle: [e8p experimental-comparison leaf](../../tools/e8p/E8PConstants/ParticleTransfer/ExperimentalPulls.lean) | `CKM.δ` (`cornerRatio_bounds`, `cosδ_eq`, `sinδ_bounds`), `CPPhases.δ_degrees`, `TriangleAngles.sin2β_bounds`, `TriangleGamma.gamma_degrees`. | D: δ = arccos(s13/(s12 Vcb)) = 67.10°, the removal corner (`EventTransfer.removal_corner`); γ = 67.06°. P: the sector readout, input angles; the sign is the wall-naming convention (`LinkFlux.flux_swapped`). The PMNS sign follows by adjunction. |
| PMNS solar: `sin2_theta12` | `ConductionRule.lepton_rule`, `ParticleAction.Transfer.HalfTurnMixing.lepton_channels`, `HalfTurnAperture.lepton_share`. | D count 10 and equal-share arithmetic. P total jump conductance π (`solar_current_iff`). |
| PMNS atmospheric: `sin2_theta23` | `FlavorInvariants.atmos_eq`, `PMNSGeometry.atmospheric_role_form`; `ParticleAction.Transfer.Theta23Wall.common_wall_cancels`. | D residual label inventory and opposite offsets. P oriented half-turn excess on μ. |
| PMNS reactor: `sin2_theta13` | `FlavorInvariants.reactor_eq`, `PMNSGeometry.reactor_event_outlets`, `ConductionRule.readout_lepton_13`. | D three spatial outlets from the dressing's event law; D readout of the parallel path. P that a transfer out of the block is an event (shared with the dressing) and the sector readout. |
| PMNS entries / J: `pmns_e11` through `pmns_e33`, `pmns_jarlskog` | `PMNS` exact unitarity; `PMNSIntervals.squared_entry_bounds`, `jarlskog_bounds`; `ReferenceFlavor.paper_on_rule`. | D ν₁ balance and adjoint sign under cited readings. Depends on angle inputs. Neutral eigenvectors remain open. |
| Top check | ParticleConstants `TopReading.top_unread` | D: a t event has no colour owner. O: a physical top event; |Vtb| from single top and |Vtd|/|Vts| from B mixing are not E8 inputs. |
| Charged-current outlet dressing: `vud_dressed` | `CKMDressing`, `CabibboDressing.q2_eq_frame_deficit`; `DressingChannels.dilation_three`. | P carrier/site axis identification and physical inheritance. D the common outlet scalar from Closure (`DressingInheritance.closure_contact_deficit`). O the undressed muon calibration and the event operator. |

These formulas are comparison targets. Their interval proofs certify the
formulas as written. They do not select the workload, rates, link matrices
or sector spectra of the physical amplitude walk. The independent geometric
J comparison is retained under its separate name, with its disagreement
proved. It is not silently substituted for the CKM quartet invariant.

## Charged-current and label-change structure

| Result | Certificate | Physical boundary |
| --- | --- | --- |
| Universal charged generator in supplied sector frames | `FlavorCurrent.charged_in_mass_basis`, `lowering_in_mass_basis` | D Uu-adjoint Ud. Identifying the frames and current with physical catalogue modes is O. |
| Neutral universal coefficient stays diagonal | `FlavorCurrent.neutral_in_mass_basis` | D for the stated complete unitary bases and common coefficients; not a radiative flavor-change amplitude theorem. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | ParticleSubstrate `TypedModes.onSites`, `liftInternal`; E8Action `SectorObservation`, `RegisterHamiltonian`. |
| Directed event J and completion | `EventTransfer.entry_of_class`, `corner_split`, `raw_isometry_iff`, `forward_completion` | The raw J is isometric only when all forward amplitudes vanish. The completion order is supplied by ParticleConstants, not a selected full current. |
| Flavor event as an admitted transition | `FlavorTransition.flavorTransition_holds`, `ckm_branch_is_born`, `ckm_branch_weights_sum` | D the event hands off between label records with Born branch weights. O each label state's `LightParams` as its ParticleAction catalogue mode; the companion update (`ParticleAction.Transfer.InCycleEvent.selected_encode`); RingReceiver field identification (ParticleAction K2). |
| Reverse jump as a removal | `EventTransfer.two_step_class`, `jump_in_two_step`, `reverse_jump_in_two_step`, `two_step_minimal_card`, `two_step_not_all_jumps`, `removal_booking_iff`, `removal_corner`, `removal_size`; `PersistenceMechanics.EventCount.removal_subtracts_weight` | D: every two-step net displacement is class 1; its 32 minimal ones are the class-1 jumps (each 4 times). So the reverse jump's transitions are a strict subset of the two-step's. Removal subtracts, so the entry 0 ← 2 has weight |κ₀κ₂|² − |κ₁|² and Re(κ₀κ₁κ₂) = |κ₁|². `CKM.δ` is this corner. P: the weights are the sector readout used for every modulus (`ConductionRule.readout`). The sign of Φ is the wall-naming convention |
| Node-hop operator test | `NodeHopPhase.internal_spacetime_zero`, `clock_clifford_chiral`, `wall_hop_chiral`, `wall_hop_eigenvalue`, `beta_step_eigenvector`, `beta_step_chiral` | Internal axis zero is not the spacetime clock component. The directed wall hop is nilpotent. Complete beta-step phases depend on a supplied duration; no node-event operator is identified |
| Mixed vector/node flux | `NodeHopPhase.mixed_flux`, `four_node_legs` | A common vector phase cancels. Opposite wall-side phases on four node legs leave conjugate(u1*u2)^2, or conjugate(u)^4 for equal inputs. The input phases and physical sector/basis map are open |
| Period-21 test | `NodeHopPhase.clock_forbids_21`; `tools/node_hop_phase.py` | Advancing the 43-clock excludes a full 21-tick return. Native spinor and static-marker orbit tests supply no 21-cycle. The sum nu+sigma is a count |
| Phase-selection tests | `NodeHopPhase.channel_phase_free`, `fourth_modulus_cos`; `tools/node_hop_phase.py` | Fixed-cost channel rate and admission ignore phase. An independent fourth modulus would fix cosine. Existing CKM modulus readouts are not independent inputs; node path, reference phase and reactive impedance laws remain open |
| Weak refresh | `ParticleAction.Transfer.RefreshLabel.refresh_keeps_label` | D sign exchange keeps the paired-class label. It alone is not a flavor-changing event. |
| In-cycle word | `ParticleAction.Transfer.InCycleEvent.generation_shift_encode`, `selected_encode`, `companion_decodes` | D on the encoded states with a supplied record/companion. Native preparation, firing and amplitude are O. |
| Three paired-class routes | `TransferGraph.three_types`, `E8Transfer.ReferenceRouting.direct_iff` | D reference-only incidence and one-wall distinctions. The carrier/wall/slot adjacency execution and physical family names are P/O. Refresh sign reversal is not a label shift. ParticleAction `MaximinRefresh` supplies balanced services, not timed event primitives. |
| Pair orientation | `OrientationDoublet.classOrder_orientation`, `weak_classOrder` | D current bank encoding; the weak partner is the signed label, not pair orientation. |
| Inclusive width | `InclusiveWidth.pmns_muon_width` | D supplied unitary mixing cancels in the inclusive generation sum; physical external-state admission remains upstream. |

ParticleAction's `CatalogueSelection.radiative_template` permits a charged lepton of a
different generation plus a photon by its labels. Physical mu to e gamma
suppression is an [open current/mixing question](TODO.md#radiative-flavor-change).
A label-only allowance is not a prediction of a nonzero amplitude or rate.

## Transfer selection after the amplitude-walk results

The old claim that all six files wait for any exponential-evolution theorem
was too broad. Their mathematics is already proved with supplied inputs.
`RestPhaseBridge.exact_energy_conserved` adds exact conservation in its fixed
momentum block. `SpinRootFamily.full_family` gives the covariant coefficient
family. Neither selects the physical generator or external modes.

| Module | D mathematics already available | Required input for physical use | Does energy conservation close it? |
| --- | --- | --- | --- |
| `ReferenceSelection` | `reference_fixed`, `reference_propagation`, `invariant_cost_tie`: continuous frame freedom at fixed reference/spectrum. | Physical reference, selected spectra and complete mode frame; a justified cost and any uniqueness claim. | No. Conservation alone selects neither reference nor frame. |
| `RelativeFrameCost` | `frameCost_zero_iff`, `gap_weighted`, plane costs and sign/conjugation ties for supplied matrices. | Operational comparison readout on the selected wall modes; identification of this cost with the physical action. | No. This algebra does not need a future evolution theorem. Its physical application does. |
| `TransferWorkLaw` | Pair-weight bound and `unique_min_concentrates`; `zero_weight_minimum`, `policyOf_balanced`. | Selected gaps, delivered nonzero workload, common period and physically admitted readout. | No. Balanced flux alone allows zero transfer and fixes no angle. |
| `TransferAmount` | `workPrice_pos_of_transfer`, `zero_is_only_free_route` for positive minimal gap and nonzero weight. | Those positive gaps and required transfer must be derived. Degenerate pairs can be free. | No. It supplies no workload. |
| `SpectralGapOrder` | `gap_chord` is exact for the defined diagonal exponential; monotone ordering follows in one chord branch. | Physical energy list and common elapsed time; chosen branch and invariant mode embedding. | No. It does not determine the energy list, branch or selected tick. |
| `ChordBranch` | `branch_iff_tick_le`, `branch_at_tStar`; conditional Delta-count specialization. | Physical spread and time units. Delta is a frame count, not a derived physical duration. | No. The one-branch condition is a window, not an eliminated spectrum hypothesis. |

The canonical placement is ParticleSubstrate `TypedModes`: spacetime spin and walls are separate from internal carrier type and charge. Generic observation, register-hop and tensor-readout results remain in E8Action. Their physical allocation, preparation, timing and prices remain inputs; the retired internal-axis realization supplies none of them.

## Canonical sources

| Concept | Canonical source / change | Meaning |
| --- | --- | --- |
| Alpha inverse | `E8Substrate.geometricIndex`; CKM wrapper deleted. | Same value. Model bounds are computed certificates, not measured inputs. |
| D, nu, sigma, chi, Delta | `E8Substrate.E8Values`; local aliases deleted. | `ChordBranch` reads a count explicitly. `WolfensteinBar.apexDenominator` is a different scalar. |
| Golden ratio | `ParticleAction.Transfer.FlavorConstants.φ` | Read by the geometric-J comparison (`CKM.pm3J`). The solar angle does not use it. |
| Hypercharge | `CarrierRepresentation.carrierStandard.l/n`; local YL/Yn deleted. | `ParticleAction.Transfer.MassTermLaw` retains bilinear/insertion bookkeeping under its explicit event contract. |
| Omitted-class set | `E8Action.GenerationEncoding.occupiedClasses` | Local pair-of-missing copy deleted; incidence proofs use this set. |
| Spectral frames | `E8Action.FlavorEvolution.hamiltonian`, `LinkExpansion.genDiag` | `MassMixing` keeps frame-freedom theorems; duplicate matrix definitions deleted. These are not scalar particle masses. |
| Matrix relabeling | `SelectionSymmetry.relabel` | Duplicate in `RelativeFrameCost` deleted. |
| Comparison price | `RelativeFrameCost.frameCost` | Exact `workPrice` wrapper deleted; period billing uses the same cost directly. |
| State probability weight | `E8Action.CommonResponse.nsq` | `Mixing.rowMass` deleted, equivalence to the norm-square sum proved; dressing reads `CKMDressing.q2`. |
| Population balance | `CapacityPartitioning.bounded_backlog_zero_drift` | `GenerationPersistence` is now its policy application; duplicate growth proofs deleted. |
| PMNS angle outputs | `PMNS.sineSquared` | Duplicate seven-form ledger and two geometric output definitions deleted. Role/form identities remain theorems. |
| Measured comparison checks | `E8PConstants.FlavorDressingBenchmarks` in Experimental.lean | CKM row/column and Z/W benchmark checks moved out of src. No e8p row or scoring change. |

Reactor role notes are owned by `PMNSGeometry.reactor_role_form`.

## Tried and retired

Git hash `f0a511e` preserves the pre-sweep text and code.

| Approach | Why retired or limited | Closing certificate / source | Git |
| --- | --- | --- | --- |
| Name physical generations by wire light-gap order | A wall-gap model does not order selected sector rest phases. | E8Action/ParticleAction degeneracy audit; `TrialityWalk.reference_ray_fixes_generations`. | `4f782e0`, `f0a511e` |
| Identify reference exchange with raw clock exchange or physical mu/tau | The transported pairs differ; physical row map is unselected. | `ParticleAction.Transfer.ExchangeConventions.exchanges_distinct`, `reference_not_raw_clock_orbit`. | This sweep |
| Treat joint energy conservation as generator/mixing selection | It preserves supplied H; it selects no H or required transfer. | `GeneratorSelection`; `ReferenceSelection.invariant_cost_tie`. | `9df4480`, `f0a511e` |
| Pick angles by flat zero-work minimization | Zero transfer is a minimum; balance adds no nonzero workload. | `TransferWorkLaw.zero_weight_minimum`, `policyOf_balanced`. | `f0a511e` |
| Equate pair orientation with the weak partner | The current bank and weak sign are separate retained data. | `OrientationDoublet.classOrder_orientation`, `weak_classOrder`. | `f0a511e` |
| Derive mixing from a fully symmetric incidence link | The doublet basis stays free; a shared protected state forces mixing zeros. | `ParticleAction.Transfer.GenerationLink.light_mixing_free`, `GenerationBreaking.pmns_no_shared_state`. | `f0a511e` |
| Shared weak-fraction reading of the old clock-ratio formula | It is an algebraic identity, not the current weak-fraction output. | `ClockRatioIdentity` (deleted 2026-12-08). | `f0a511e` |
| Omitted-class names 2, 1, 0 for e, mu, tau (wall readout) | A different row convention from the PMNS rows; the family order is set by the ParticleConstants rows. | `ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.MassHop.ladder_order`. | `f0a511e` |

Working details and conditional hypotheses stay in Lean module docstrings.
The source is the ground truth. Build changed modules with `./build.sh fast`,
check downstream files with `./build.sh lean`, and run `./build.sh audit`.

## Shared node sources

Generic `NodeElimination` and `ReferenceRouting` are now in E8Action;
internal-axis `ExchangeAxis` counts are in E8Constants. Imports and theorem
references use those canonical locations. No duplicate ParticleTransfer sources remain.
`KronSeries` retains its flavor-specific comparison; generic network identities
remain in E8Action `KronReduction` and `NodeAmplitude`.

## Texture-zero mass ratio (retired 2026-12-08)

`TextureZeroReadout` read ms/md = cot(pi/14)^2 = 19.196 from the Gatto-Sartori-Tonin relation, with
the up-side rotation set to zero (`DownSectorCarriesCabibbo.negligible_up`) and the CKM sine entry
pi/14 read as an angle. ParticleConstants derives ms/md = 19.965 (`LightPair.s_over_d`; FLAG-based 19.89(48)),
and ParticleConstants rows put the up rotation at sqrt(mu/mc) = 0.0445, not zero: the omitted term is the 4 %
gap. The module is deleted (git history); e8p's `ms_over_md` reads ParticleConstants. `TextureZero` (E8Action)
stays. With both ParticleConstants terms, the GST form |Vus| = |sqrt(md/ms) - e^{i phi} sqrt(mu/mc)| matches
`CKM.s12` at phi = 85.1 degrees (ParticleTransfer TODO).

## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Current/mixing rules, including ParticleAction.Transfer.GenerationCurrent/GenerationWeak (the family order is set by ParticleConstants) | GenerationKeys; ParticleAction identity; ParticleConstants masses; E8Action generic identity/algebra | HadronSubstrate and later decay/mixing adapters | Check ParticleAction.Transfer.ExchangeConventions and the admitted current/basis. Do not redefine the key or infer family names from an index. |


## One-reference CKM factors

CKM now reads ParticleAction.NodeLaws.OneClassNode and one_class_node. rot23_one_reference,
rot13_one_reference and rot12_one_reference prove fixed reference classes 0,1,2 and hence
identity reference row/column plus a unitary 2x2 complement. ckm_one_reference_product
combines these with the unchanged ckm_eq_product. The algebraic acting reference order is
2 -> 1 -> 0 (rightmost first); existing transfer-class names are 0 -> 1 -> 2.
No angle, phase, number or product ordering changes. This is a conditional block-form
identification, not a derivation of those physical factors or of their chronological order.
Reference Economy selection and the event-to-service map are named premises (ParticleAction
TODO). Flavor imports ParticleSubstrate in the permitted direction.


## Reference/order result and proposed ownership

ParticleAction.NodeReferenceSelection proves the singleton-vs-larger-support comparison for
arbitrary positive edge prices, under explicit nonempty/candidate/complete-cost admissions.
Forward composition leaves three reference orders; tools/ckm_order_check.py compares all six
orders, and the data select none. No angle or CKM order is changed.

What the node and flavour runs of 2026-12-12 to 12-15 showed (the weak vertex is flavour-blind;
mixing is a relative frame; a generation change moves the whole packet; coherence needs the
companion's return) is in ParticleAction OVERVIEW, "Flavour transfer" and "Lessons". The probe
modules `ScheduledCKM`, `QuarkAction`, `CurrentProbe` and `ProbeLimits` were retired then; git
keeps them.

The audit-only tools/flavor_split_report.md covers every ParticleTransfer Lean module and the
root facade: 78 primary Action (mixing, current/amplitude and node-passage/work laws) and
6 primary Transitions (population rates, admitted events, widths, flux/density, rate readouts).
Each row includes a reason, proposed path and every project incoming/outgoing import edge.
Fourteen modules can move individually under current import ranks, 70 in dependency-closed
waves; the complete proposed split has nine boundary violations. Mixed work/rate helpers and
facade exports need separation. No files or namespaces were moved.

## Tau comparisons

Both first-row readings remain visible downstream. `HadronTransitions.TauHadronic` reports
  `RtauUndressed`/`BeUndressed` (raw `vud`, `vus`) and `RtauDressed`/`BeDressed` (uniform `q`,
  `q² = 515/516`), neither canonical. Data pulls are in e8p (`tau_be_*`, `r_tau_*`, `tau_lifetime_s_*`).

## Lepton action tests

LeptonAction.share_iff reduces the supplied atmospheric share to the
strength condition (21−π)Wμ = (21+π)Wτ for a positive total. A symmetric
pair with common overlap cannot supply it. transverse_zero proves every
linear response to the three transverse refresh displacements vanishes
on the lepton axis. A charged-current outlet need not be that response.

The quark removal rule of EventTransfer fixes the corner cosine under
the subset booking. Its sign convention for J comes from wall naming.
For the lepton inputs a = s12, b = s23 c13, d = s13 and k = |cos δ|,
LeptonAction.removal_excluded proves kab < d, kad < b and kbd < a
using PMNSIntervals. The closest ratio d/(kab) ≈ 1.07. Thus no assignment obeys the analogous equality,
even allowing the opposite cosine sign. This is a check of the supplied
PMNS reading. It does not determine the physical mass frames.
