# HadronConstants — checked declarations and physical obligations

The composite execution these ledgers read is in [HadronAction](../HadronAction/OVERVIEW.md).
Open work is in [TODO](TODO.md); decays are in [HadronTransitions](../HadronTransitions/OVERVIEW.md).

| Module | Checked content | Additional physical obligation |
|---|---|---|
| `CompositeMasses` | six proposed masses, bounds and radius formula | derivation of the supplied ledgers and radius reading |
| `CompositeTemplate` | common row, switch coefficients, closed and open identities | work owner, primitive events, price and dynamics for each coefficient |
| `HadronTemplate` | closed nucleon identities; n − p; the Λ template | the ledgers themselves and each rest coefficient |
| `NucleonBase` | proposed nucleon base on the cone; proton/neutron footprints | occupied cone and funded covering saving |
| `NucleonLedger` | proposed rows sum to the nucleon ledgers; split-pricing identities; proposed Delta spin increment | primitive ownership, joint spin service and boundary/binding dynamics |
| `MesonLines` | ceilings of mass phases, conditional binding fits, pi0 phase partition, π⁰ refresh row identity, π⁺/K⁺ interface line prices, kaon seven-line binding fits, K⁺ row-vs-charged-line bound | actual line modes, mass equalities and reservation ownership; timing of the nine returns and refresh-landing convention; split of the seven kaon line indices into χ base vs σ register and the s̄ direction-register service word |
| `SpinFlip` | algebra of the proposed signed pair-price spectrum | joint spin dynamics and environment dependence; absolute rests |
| `MagneticShare` | magnetic operator counts; equal shares under explicit permutation symmetry; proposed core moments | probe-response operator, symmetry and effective inertia |
| `SpinFlavorMasses` | positive mass differences against selected finals | a dynamical margin model |
| `ColemanGlashow` | identities for supplied one-body plus pairwise accounts | these identities do not validate a universal pair mechanism |
| `StrongDressing` | comparison-only interval bound for a supplied perturbative polynomial and explicit coefficient/input intervals | derivation of QCD coefficients from PM, certified physical running/threshold solution, common colour scale or model uncertainty bounds |
| `Values` | public mass, radius, template and response exports | inherits the statuses of its owners |

## Spin: an unresolved joint record

`PairSubRecord.held_on_all_colours` accepts every candidate under a supplied colour-blind
readout. `held_states_need_levels` requires an injective encoding and gives a metadata
cardinality lower bound. Reading levels as lines reserves capacity; it does not fill them or
establish independent registers for overlapping pairs. The same `StateIdentity` result can
apply to a joint whole-held reading; a joint candidate space, update and demand must be supplied.

`CompositeTemplate.row` accepts an optional spin sector. `SpinFlip` uses
the same `withSpin` operation on isospin means. `delta_row_spin` links
the occupation and signed accounts. `additive_gap_tie` holds independently
of the price assigned to each pair type.

`PairSpin.alignedPairs` is the canonical triplet-projector sum in a specified total-spin sector.
For three parts its spin-half value is 3/2. Overlapping pair projectors need not commute, so that
sharp sum is not a count of simultaneous classical persisting pair records. The duplicate
`PairSubRecord.alignedPairs` has been removed; `NucleonLedger.spinOccupation` uses `twoS` and the
canonical `PairSpin.alignedPairs twoS 3`.

`flipPrice` retains the borrowed product response reading. No new price is inferred from minimum
line counts. A universal additive pair-only light–strange price with the supplied spin weights
forces Sigma*−Sigma = Xi*−Xi. A joint service law or an additional spin-dependent whole term is
needed to avoid that constraint. The proposed common nine-level baryon reservation and its
occupation are not established by independent-pair encoding bounds.

## Review (2026-12-18)

**One composite row.** `CompositeTemplate.row` reads `Closes`, `Charged` and
`lineParts` from HadronAction. Its default `proposed` record supplies the unproved
coefficients for the six catalogue entries. `protonWith` and `neutronWith` vary
only the Toll count and Margin divisor. The e8p matching proofs document why
these coefficients are data-selected. The row does not predict additional rests.

`open_cells` collects the two half-steps into χ + σℓ cells. `closed_row` gives
the template plus the interface rest. `NucleonBase.row_eq_cost` converts the
same coefficients into integer footprint fields and a fractional residual.
`NucleonLedger.neutron_minus_proton_systems` cancels the common terms.

**Electric reader.** For a quark list, Q + signed down content = 2B
(`ElectricReader.quark_balance`). In charged-minus-neutral order, π, K and N
all change (Q, content) by (+1, −1). A linear price aQ + b·content gives
a − b three times. Even an arbitrary open-row function of these two
labels ties π and K (`meson_read_tie`) if the line hold is additive.
The proposed shifts have signs +, −, −. The line-dependent content in
`proposed` matters. PM-5 §7 assigns the common loop load −α(σ−χ)/χ
and the closed proton load −α(D+1/D). The nine charged returns are common to the two mesons.

For π⁺ during its lifetime and p on a balanced shell, `shell_reading`
requires flux −1. The neutral partners require net zero, allowing
cancelling contributions. `shell_discount` preserves the demand bound
at unchanged flux. `proton_flux_no_floor` additionally needs disjoint
shells and bounded aggregate demand. Neither determines a finite
anchor price. PM-3's interface needs an incident drive and a population
of required registrations (`WireReferenceCost`). `PairSubRecord.meson_needs_nine`
counts distinguishable states for either charge, without a visit schedule.
`ColourReturns` supplies refresh coverage. The valid return reading gives
nine for either meson and one for a baryon. `lightDown_catalogue` counts
d and its conjugate alike. `kaon_content` now reads the neutral kaon remainder `(σ+χ)/2` and
the charged remainder 0; the old crossed-total residual is retired. Neither the line register
nor closing orientations establish the half-support price by themselves.

`TollGovernor.emissionBoundary_weight` prices the uniform boundary event
(334 favourable addresses), while `CorrectionsII.toll_formula` prices a probe.
Binding has no event identification selecting either or the corresponding
Margin repair. For a neutral comparison, `NeutralCarriers.repaired_live_cannot_read`
and `NodeLaws.reference_drive_free` leave the drive open even at fixed
transmission. The ratio six still assumes common transmission and the banked allocation.

`pion_content` uses PM-5’s MAP intersection (one credit per boundary–wire incidence) and one symmetric flip per cycle. `ChannelShares.unitShare_symmetric` determines the individual share. The cardinality alone supplies neither event. The same flip share is the coupling of the derived light q q̄ binding (`HadronAction.PionExecution.openPairBinding`); `pion_content_flip_coupling` proves the content flip term and the binding coupling are one object, and `pion0_binding_holds_derived` removes the supplied binding from the π⁰ row. `pion0_inventory_row` matches the π⁰ refresh inventory to the row, and `pionPlus_interface_per_refresh_eq` bills the π⁺ line at `pion_charged_returns` (the nine colour returns less the loop load) with the local per-payload colour exchange in HadronAction `MesonInventory`. The remaining premise is the temporal placement of those nine returns and whether the refresh landing is the paid ninth return or the refresh event (`colourRefresh_registered_card` gives eight non-refresh registrations).

For the kaons, `kaon_binding_coupling` identifies the shared binding coupling `−χ·halfTurnShare`
with the derived strange-exchange coupling (`HadronAction.KaonExecution.strangeExchangeBinding`,
`halfTurnShare = π/14 = CKM.s12`); `kaon_charge_load` proves both rows share the open charge load.
`kaonPlus_interface_per_refresh_eq` bills K⁺'s line at the same nine charged returns less the loop
load; `kaonPlusChargedTotal_lt_kaonPlusOverhead_refresh` proves that line alone is below
`kaonPlusOverhead`, and `kaonPlus_charged_line_only_insufficient` proves a charged-only line
cannot carry K⁺'s row with seven part lines within π.

**Content per extra light d.** `contentPerExtraLightD` is the half-support rule:
`closed_content_support` and `neutron_content_support` read the closed interface leg count
`σ + χ = 7` (`BoundaryInterface.interface_leg_count`), and `kaon_content_support` reads the
line-bearing occupancy `χ + σ = 7` (`StrangeCarrier.kaon_occupancy`). One extra closing
orientation carries half of that support, `(σ+χ)/2 = 3.5`; an open line-free composite has zero
(`contentPerExtraLightD_active`, `contentPerExtraLightD_inactive`). `nucleon_content` and
`nucleon_content_perLightD` recover 3.5 for N, `kaon_content` and `kaon_content_perLightD` give
3.5 for K⁰ and 0 for K⁺, and `pion_content_perLightD` gives 0 for π. Thus one rule covers π, N
and K. The narrow premise is the half-support price per extra closing orientation; the library
supplies the support cardinalities, not that price. All four old free kaon coefficients (`Dπ`,
`−1/√2`, `Dσ`, `−σ`) are deleted.

**Kaon rows after re-booking.** Both rows now share the hold/strange-step, binding coupling and
charge load. `KaonExecution.kaon_held_valid_returns` still gives 9 valid colour returns. The old
rows K⁰ ≈ 973.8032 m_e / 497.6124 MeV and K⁺ ≈ 966.1003 m_e / 493.6762 MeV become K⁰ ≈ 962.2923
m_e / 491.7303 MeV and K⁺ ≈ 967.7923 m_e / 494.5408 MeV. The derived rule therefore reverses the
K⁰−K⁺ ordering (+3.936 MeV measured vs −2.811 MeV derived) and moves the rows by −5.88 MeV /
+0.864 MeV; no fitting was used. Open: the split of the seven line indices into χ base vs σ
register, the s̄ direction-register local service word, and Λ's own content/binding services.

`margin_domains` checks PM-5’s one neutral domain and χ charged boundary domains. `ProtocolToll.identical_channels` gives −1/3 for three equal position channels. No circuit theorem identifies those wires with independent Margin repairs. Keep the historical coefficient scan.

**Subsystems and pillars** (as in ParticleConstants `RowTemplate`):

| Subsystem | Nucleon term | Pillar | State |
| --- | --- | --- | --- |
| A. Capacity Partitioning | hold Δ² (closed) or χ + σℓ/2 cells (open) | Capacity | Derived from the parts (HadronAction `Closes`, `ClosedHold`) |
| B. Reversible Encoding | colour and spin record | Map | `withSpin` applies the pair reading once relative to N or π. `spin_anchor` leaves their rows unchanged |
| C. Impedance Matching | reference −1/D | Rule-1 credit | Symmetric share derived; funding open |
| C. Impedance Matching | covering −πD | Protocol | Derived: the ud pair's run (`residual_is_pair_run`) |
| C. Impedance Matching | binding: n · tollTerm − marginTerm / j | Toll, Margin | Legs reduced to cited readings (`nucleon_binding_legs`: position wires 3, plus boundary wires 2 when charged); Margin divisor open (data-selected 2, 1) |
| C. Impedance Matching | charged term: one electron unit per valid colour return of the electric reading | Rule-1 hold (state identity) | In the row for every charged composite (`chargedReturns`: p 1, π⁺ 9, K⁺ 9; `pion_charged_returns`) |
| C. Impedance Matching | charge load −α(σ−χ)/χ (open), −α(D + 1/D) (p) | charge load | Cited PM-5 readings |
| C. Impedance Matching | content: σ/2 (n), open chiral leak (π), line/closed half-support per extra d | content | One switch rule: per extra light d 0 (π, open line-free), 3.5 (N closed, K line-bearing); half-support price is the narrow premise |

Before this review `NucleonLedger` listed the reference and covering under Encoding and the
binding under Capacity; the particle rows book all of them in C.

**What carries real structure.** The closure switch, the hold, the covering and the reference
share come from the parts. `SpinFlip` prices eight baryons and five mesons from N and π with one
pair rule (Λ −0.15%, Σ −0.41%, Σ* +0.21%, Ξ +1.11%, Δ +1.42%). `ColemanGlashow` shows that any
one-body plus pairwise rule passes the Coleman–Glashow test, so that test cannot choose among them.

**What is per-hadron.** The remaining content entries are the open chiral leak (−χσ plus the
shared flip share for π), the proton content −1, the neutron absolute content σ/2 (whose
difference from −1 is the shared extra-light-d rule), the K⁰ remainder 3.5 and K⁺ remainder 0, and
the nucleon Margin divisor. The four old kaon coefficients are deleted. The charged term, charge
load and binding legs use shared readings. The remaining workload assumptions are listed in TODO §1.

## Template identities and preserved values

Pion and nucleon formulas are `template + rest`. The kaon rows include an
additional `strangeStep`: `template + strangeStep + rest`. The half-step template and full
`StrangeCarrier.mesonOccupancy` are alternative proposed account views; finite direction
cardinalities do not select either physical occupation. The Lambda export remains a template
without a derived Lambda rest. `SpinFlip.lambda_rest_systems` identifies the inherited nucleon
rest but does not prove that Lambda inherits it. `lambda_default_test`
shows that extending the default closed neutral branch gives exactly
neutron + strangeStep. Its interface ignores the change from two light d
slots to one. The comparison gives 1114.629 MeV against 1115.683 MeV.
The spin mean gives 1113.982 MeV and the template 1113.479 MeV. None
establishes which interface the line-bearing singlet maintains. Λ can reuse
`contentPerExtraLightD_active` (closed support half = 3.5) and the `bindingCoupling` slot, but its
own content and strange-exchange binding are not derived.

The consolidation changes no exported mass, strange-step coefficient, magnetic
core value or Delta increment. It corrects demand allocations, removes a duplicate spin count
and marks unproved identifications. All experimental comparisons and structural counterexamples
belong in `tools/` or `e8p`, not in new source constants.
