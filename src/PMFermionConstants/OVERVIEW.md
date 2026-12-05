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
| C Mass Interface | 3 Impedance Matching (PM-3 System 5) | Coupling to the scalar link; boundary terms: reference credit (Rule 1), holonomy, Toll legs | No: on when a boundary is regulated (tier >= 1) |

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
| Boundary credit | C, Rule-1 credit against Map (parent's Map pays; not a negative Map term) | chi (two boundary-point coordinates) | Named premises |
| Margin | record, Margin | Delta * marginTerm / provision | Named premises |
| Governor | record, Governor | 0 (minimal provision) | Named premises |
| Carried area | C, Capacity | chi per Delta^2 (tier-two carried link) | Named premises |
| Carried suppression | C, Governor | sigma per line event per boundary coordinate | Named premises |
| Return coordination | C, Protocol | D (tier-two carried returns) | Named premises |

| Premise class | Meaning | Count |
| --- | --- | --- |
| upstream | Proved elsewhere | 33 |
| definition | Cited reading of a PM definition | 44 |
| mathematics | Standard mathematics, not proved here (no physics laws) | 3 |
| model | Not forced. Open work (`CoefficientPremises.workList`) | 8 |

Leading-term `model` premises: configuration support typing, `LocalizationByBoundary` (sigma);
no owned colour boundary (D); `ReserveMarginIdentification`,
`ZeroReserveIdentification` (B). Corrections: `ThreeBodyWeakBound` (payload retention) and `TwoBodyWeakWidth` (budget) are Standard Model formulas, reclassified from mathematics to model; `BoundaryHolonomyOwnsPath` (holonomy).

Settled by theorem: `CouplingReadout` (`MassInterface.coupling_from_response`),
one reference cell (`ColourRecord.reference_cell_selected`), `CompleteLegActivation`
(`CorrectionsII.complete_of_persistence`), `MarginRadius` (`CorrectionsII.margin_radius_selected`), own colour cadence
(`RegulationForcing.colour_cadence_not_parent`: the parent clock reads the colours apart),
zero colour time subtraction (`RegulationForcing.colour_zero_subtraction`), unanchored colour
frame and in-band reference (the vacuum reference has no colour response), and
`ColourConfigurationIdentification` (a reading of `configDim`),
`BoundaryReferenceShared` (`BoundaryCredits.credit_independent_of_chart`), and
`ConeDimensionIdentification` (`SupportDimension.held_is_support_dimension`: a tier holds the
support dimension of what it regulates), and the family ladder
(`MassHop.distinct_levels`, `ladder_least`: Nested Rule 2 Reversible Encoding at the mass interface).

Held dimension equals the support dimension of the regulated coordinates; support
dimensions stop at 2 (`no_support_dimension_three`), so the tier above boundary is the
budget level. Which tier each generation holds follows from its mass link: `MassHop.closing_pattern` (no, some or only long branches) priced by `PersistenceMechanics.BranchPricing` gives point, line, area (`refresh_pricing`, `ladder_order`). Quarks: after the EP chart fixes the up-quark link is the neutrino's and the down-quark link the electron's (`EPLabelGen.links_follow_sector_links`); with the rest rule (a record at rest sits on a pure time step; those exist only at the first generation, `MassHop.time_steps_first_generation`, `rest_on_time_steps`) and the family ladder (a family's generations need distinct levels by Reversible Encoding, `MassHop.distinct_levels`; Economy takes the least such levels, `ladder_least`) the patterns give leptons and down quarks 0, 1, 2 and up quarks 0, 2, 3 (`MassHop.down_pattern`, `up_pattern`, `declared_tier_sets`). The tier-1 coefficient is A's fresh count sigma per held event (`RegulationForcing.lepton_row`). A has no fresh tier-2 coordinate (`TierTwoGap.A_has_no_fresh_two`) but keeps its line (`Localization.line_inside_area`); the tier-2 area is C's carried subsystem: carried area chi Delta^2, Governor suppression of self-aliasing (`Localization.carried_suppression`) and coordinated returns D (`MassHop.third_return_coordination`). The hop data is the same on all ten aligned clock placements up to glue-key labels (`tools/mass_hop_placements.py`); each is the certified placement moved by a word of clock-silent reflections, which keeps every clock reading (`ClockSymmetry.moveBy_preserves_clockReading`, `moved_placements_aligned`, `moved_placements_distinct`). The neutrino link ends on the map-invisible channel, so the charged interface gives nu no ladder (`MassHop.neutrino_link_unread`).
`GenerationSharesCone` is a row premise (shared-cone floor), not a coefficient premise.

### Generations

The canonical upstream type has three keys (`PMSubstrate.Generation.card`).
KA `GenerationClock` supplies their clock geometry. `silent_tier_square` gives silent-root counts 0, 2, 8 = 2 n^2 at the
reordered keys (observation only). These silent roots are the in-phase lepton mass hops
(`MassHop.in_phase_hops`); the hop key is the generation key (`MassHop.hop_key`). The
open item is the key-to-tier map.

`RegulationForcing` termination and the deleted `GenerationCount` tried to derive
the count inside A. They are superseded.

### Rows

One template (`RowTemplate.row`): held provision less the unit, plus pillar terms switched on by the record (tier; closing branch or carried; owned boundary). e, mu and tau are instances (`row_e`, `row_mu`, `row_tau`; switches from `MassHop`, `lepton_switches`). Colour rows (`colourRow`) leave the carried slot as a parameter.

| Row | Tier | A | B | C | Status |
| --- | --- | --- | --- | --- | --- |
| e | 0 | 1 (unit, Margin floor) | none | none | Unit by definition |
| mu | 1 | sigma * Delta | none | -chi, -pi*chi, (sigma+chi) a/(1-a) | Conditional (v2) |
| tau | 2 | carried area chi Delta^2; A line sigma Delta; carried suppression -chi sigma Delta (`Localization.carried_suppression`) | none | reference credit -chi, legs as mu; Protocol -D (`third_return_coordination`), no holonomy (`loop_within_refresh`) | Conditional (named premises) |
| s | 1 | D * Delta / eta | colour record | colour Protocol in [0, pi] | Conditional (v1 interval) |
| b | 2 | D * Delta^2 / eta via shared cone | colour record | as s | Underived (cone tier comes from tau's tier) |
| t | saturation | budget level | weight ~0 | y = 1 | Conditional |
| u, d, c | - | - | - | - | Not derived (first-generation kernel; charm shift) |

Comparison scales (`ReadoutScale`): charged leptons and t on shell; c and b at their own mass; u, d, s only through composites.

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
| Double duty | chi was both C's boundary and A's tier-2 increment | A keeps no tier-2 coordinate (`TierTwoGap`); tau's area is C's carried subsystem (`MassHop.third_area`) |
| Wrong pillar | tau's line term was sought in Toll, which only adds | Moved to the carried subsystem's Governor (`Localization.carried_suppression`) |
| Double count | Unit billed for isolated rows only; Margin added on top of the electron floor | `UnitSubsumption` |

The meanings of 2 (`SubsystemAudit`): dim S^2 (reference credit), chi(S^2)
(holonomy), two orientations (Toll boundary legs; the two carried copies of the
tau area), chi(S^0) (tier-2 slice ends, a retired A-side candidate).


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
| Toll non-aliasing as the source of tau's -sigma Delta | PM-1's sign rule: Toll spends, only Governor and Protocol lower a count; under Toll's uniform measure the exclusion is sigma Delta / D, not sigma Delta | `PersistencePremises.restriction_lowers`; now `Localization.carried_suppression` (Governor) |
| Worldline double-count, per-tick exclusion, Margin-distinction and parent-funding readings of tau's line term | Inconsistent unit, wrong multiplicity, gives chi Delta^2, or no PM rule | FC TODO history in git |
| Two-wall Protocol 2 pi | One eigenmode spans both chiralities; a 2 pi rotation gives one sign | Tier Ladder v2 review |
| Tier-1 leg count sigma; one-flip Protocol pi | Wrong subsystem (A rule applied to C) | `BoundaryInterface` |
| chi * Delta^2 as tau's tier-2 term | chi belongs to C | `TierTwoGap` |
| Generation count derived in A | Count is upstream (`GenerationClock`) | `CoefficientPremises` |
| Generation tier from A-side geometry (lazy walk, cone over the silent span, tier = silent dimension, silent packets, breaker count) | The spacetime walk is generation-blind: key zero, same counts at every key | KA `LineCount.root_zero_key`, `root_counts_at_key`; `GenerationClock.tier_not_silent_dimension`; EP `TierLedger` |
| Full silent span as the tier-2 holding | A held four-dimensional region exceeds the budget | `Localization.budget_between_volume_and_four` |
| Up shift from a conjugate-link orientation flip | The two isospin links are antipodal (`MassHop.isospin_links_antipodal`), orientation reversal is PM-1's invisible symmetry, and relative to the vacuum link it is the e/d link that is reversed, not u | `MassHop`, `PMConstants.LinkMass.link_charge_one` |
| A-side tier-2 area from complete endpoint comparisons on cone slices (`TierTwoRegulation`, `SliceBoundary`, `NerveReading`) and its midpoint line price | A has no fresh tier-2 coordinate and the walk is generation-blind; the tier-2 area comes from carried mass-link round trips | `TierTwoGap.A_has_no_fresh_two`, `MassHop.refresh_pricing`; modules deleted, git history |
| Top saturation from hop-leg reserve (short forward leg of the up third generation) | The left-right hop is the record's internal step, not Rule 3's bulk-to-boundary interface, so its legs carry no reserve meaning | `MassHop`; PM-3 System 5 |
| Hop lag statistics alone as the tier | Index 1 is a point (rest packet), but indices 0 and 2 scale alike (about Delta by final separation, Delta^2/2 by swept region) under both Economy and uniform branches. Nested repair also fails: the return half-step of a hop reads the negative, so an out-of-phase hop is always undone by the return and failures never nest | `MassHop.rest_packet_iff`, `in_phase_per_packet` |


## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Generation mass readings: Tier Ladder, MassHop, GenerationDiagonal, LightSplit and CriticalLoop/CriticalSpectrum | GenerationKeys; KA clock/typed walk; EP placement; PMAction generic spectra/Schur laws | PMFlavor consumes mass results; downstream composites consume the established ledger APIs | Check physical admission, carriers, detuning, held region and currency here. Clock geometry alone does not set these. |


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
