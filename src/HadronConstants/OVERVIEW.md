# HadronConstants — checked declarations and physical obligations

The composite execution these ledgers read is in [HadronAction](../HadronAction/OVERVIEW.md).
Open work is in [TODO](TODO.md); decays are in [HadronTransitions](../HadronTransitions/OVERVIEW.md).

| Module | Checked content | Additional physical obligation |
|---|---|---|
| `CompositeMasses` | six proposed masses, bounds and radius formula | derivation of the supplied ledgers and radius reading |
| `CompositeTemplate` | common row, switch coefficients, closed and open identities | work owner, primitive events, price and dynamics for each coefficient |
| `HadronTemplate` | closed nucleon identities; n − p; the Λ template | the ledgers themselves and each rest coefficient |
| `NucleonBase` | proposed nucleon base on the cone; proton/neutron footprints | occupied cone and funded covering saving |
| `NucleonBooking` | conditional gross-to-net booking, boundary requirements and comparison of Toll and Margin prices | identify the paid occurrences and disturbance domains |
| `NucleonLedger` | proposed rows sum to the nucleon ledgers; split-pricing identities; proposed Delta spin increment | primitive ownership, joint spin service and boundary/binding dynamics |
| `ThreeSystems` | **the row of a nucleon by its three systems (room, record, interface) and their pillars**. One switch, the wires of the boundary with flux, gives the counts of Toll and Margin of both nucleons (`counts`). `nucleon_row` has the whole row from it | one Toll for each wire in use, and one Margin term shared by the wires with flux; the content |
| `StrangeCost` | **what one s costs a whole, with the spins taken out**. The rows of the kaons have two steps for the s and that of the Λ has one (`two_in_kaon`). The Λ less the nucleon has no spin price in it (`lambda_clean`), and the kaon less the pion has (`kaon_mixed`). `one_cost` is a test with no spin price in it. By hand it gives `349` for mesons and `346` for baryons, so one cost for both, and the second step of the kaons belongs to the spins | the price of a pair of spins as one unit times two ratios; the step itself |
| `MesonLines` | ceilings of mass phases, conditional binding fits, pi0 phase partition, π⁰ refresh row identity, π⁺/K⁺ interface line prices, kaon seven-line binding fits, K⁺ row-vs-charged-line bound | actual line modes, mass equalities and reservation ownership; timing of the nine returns and refresh-landing convention; shared-term recheck for the kaon content gap |
| `SpinFlip` | algebra of the proposed signed pair-price spectrum | joint spin dynamics and environment dependence; absolute rests |
| `IsospinSteps` | **the `σ/2` of the neutron is `σ` from the quarks less `σ/2` from the charge of the proton.** The parts of masses, spins and charges for three pairs (`masses`, `electric`). With the price of a spin, `Σ⁻ − Σ⁺` is `15.63` to `15.66` and `Ξ⁻ − Ξ⁰` is `13.13` to `13.16` electrons (`sigma_is`, `xi_is`), `7.99` and `6.72` MeV against `8.08` and `6.85` by hand. No row changes | the electric part `σ/2`; that `σ` stands after the share of the spin; the price of a flip |
| `WaysOut` | **which hadrons can go with the kinds of their quarks kept.** Λ, Σ, Ξ and Ω are closed, and Δ, Σ*, Ξ*, ρ, K* and φ are open, all ten as seen. With the rows of `SpinFlip` and no measured number. The rule of `IsospinSteps` holds for the Δ (`delta_step`) and not for the kaons (`kaon_step`) | how fast an open one goes; both prices are premises |
| `MagneticShare` | magnetic operator counts; each quark of p and n has one third of each reading, from their state (`part_share`); proposed core moments | probe-response operator and effective inertia |
| `SpinFlavorMasses` | positive mass differences against selected finals | a dynamical margin model |
| `ColemanGlashow` | identities for supplied one-body plus pairwise accounts | these identities do not validate a universal pair mechanism |
| `StrongDressing` | comparison-only interval bound for a supplied perturbative polynomial and explicit coefficient/input intervals | derivation of QCD coefficients from PM, certified physical running/threshold solution, common colour scale or model uncertainty bounds |
| `Values` | public mass, radius, template and response exports | inherits the statuses of its owners |

## Row ledger (2026-12-20)

One canonical row (`CompositeTemplate.row`) gives every composite. Its units are shared. Its
coefficients come from `proposed`, which selects a set by three switches: `Closes`, `Charged` and
`lineParts`. So each composite has its own coefficient set, and a switch is not a rule. This
ledger gives the status of every term. Values are in m_e.

Status key: **D** derived in Lean; **C** cited PM reading; **P** paper draft (proposed);
**S** selected by matching data; **O** bookkeeping offset (no owner).

### Shared terms

| Term | Composites | Value | Status | Owner / note |
|---|---|---|---|---|
| Cone hold Δ² | closed | 1849 | C | `CausalCone.causalCone_eq_sq`; the hold is Capacity |
| Cell hold χ·G (G = `geometricIndex`) | open | 274.072 | C | one cell = one minimal defect |
| Line cost σ/2·G per line part (`strangeStep`) | K, Λ | 342.590 | P | half-step; no occupation or currency (`lineCost`) |
| Covering −πD | closed | −12.566 | C | Same reading as the particle holonomy −πχ (HadronSubstrate pillar map). `covering_removed` gives the saving if four π traversals are in the gross bill; locating them needs the sub-visit operation word (SCOPE) |
| Reference −1/D | closed | −0.25 | C | Same reading as the particle Rule-1 credit (SCOPE: one shared cell booked once across D rows; `SingletReference`). `reference_funding` gives one event shared by D claims; locating it needs the sub-visit operation word (SCOPE) |
| Toll legs × `tollTerm` | p: σ, n: σ−χ | 5.9e-5, 3.6e-5 | S | position and charged boundary wires (`nucleon_binding_legs`). With the Margin divisor this is one switch and not two (`ThreeSystems.counts`). The cover word does not select these registrations |
| Margin `marginTerm`/divisor | p: χ, n: 1 | −1.5e-6, −2.9e-6 | S | `closed_coverage` verifies support under the cutoff. Independent repair domains open |
| Charged returns | π⁺ 9, K⁺ 9 | | D | `held_return_counts` (C) on `validReturns`. Interface electric hold. A closed whole has paid its one return in its hold |
| Charge load | p: −(D+1/D)α; open: −(σ−χ)α/χ | −0.031, −0.011 | C | Outlet update and incremental price open |

### Nucleon operations still required by the ledger

| Named premise | What the local execution must establish |
|---|---|
| Cone occupation | Gross amount derived for stationary realizations (`gross_hold`). Identify the service inside each priced mode visit and the work shared with the marker. |
| Neutron content allocation | Exhibit net work σ/2 outside the fixed-cone redistribution. It is not work in ticks over all states (`JointRoutine.nucleon_ticks`) or at rest (`RestTotal.nucleon_rest`), and it is not electric (`ElectricSplit`). |
| Reference funding | Exhibit the already paid interface visit and a transitive action on its four claimants. |
| Cover reuse | Show that the two independent double-stream payments occur in the gross inventory and are replaced by existing steps. |
| Wire registration and repair domains | Identify which wire landings incur the sampled cell Toll. Independently identify the repaired records sharing the Margin credit. |
| Outlet response | Identify the proton's loaded interface operation and the displaced work giving the cited charge credit. Zero incident transfer fixes no such price. |
| Spin exchange | `PairExchange.generator` gives levels 3/2 and 3. For equal pair angle θ the unwrapped Δ − N difference is 3θ/2 per tick per independent copy. The common 3θ/2 term also acts on a pair singlet with a spectator. Removing it reproduces a collective projector but changes absolute work. The proposed 9/2 lines still needs θ = π and three additive copies in that reading, or equivalent funded work. The binding has selected neither. |

**Gross hold.** `gross_hold` equates the local owner sum to `hold` for both
nucleons. The stationary word contains 129 part ticks, 43 shared marker steps
and 473 interface visits. At this resolution no binding step costs π and
every interface visit costs more than two. The independent cover and the
unit reference event in the conditional baseline below cannot be identified
with intact visits of their respective owners. The numerator 1849 prices
work over a refresh. Its native cone slices have varying sizes.

**Operational booking.** `row_from_operations` reads the existing row on one
43-tick baseline if the gross hold contains both the reference visit and the
independent double traversals. It removes those traversals, credits one share of
the visit, and leaves the stored binding and boundary visible. The event tags
are a conditional decomposition. No part of the proof establishes that the gross
inventory contains those events.

`boundary_requirements` isolates the remaining net boundary before the outlet
load as 0 for p and σ/2 for n. The one held singlet return remains in the
gross electric reading. `occupied_line_floor` and `electric_split` show why
reserving only necessary lines cannot price it. Every interface line is already
occupied, and a unit can be split out of any visit without changing its bill.
`stream_split_fits` admits even 2π per refresh in the part difference, while
`cone_reallocation` cancels every such change against the interface.

### Content (`proposed.content`)

| Composite | Content | Status |
|---|---|---|
| p | none | The one return of the singlet is work of the interface, and the hold of a closed whole has paid it (`chargedReturns`). The row had `+1` for this return and `−1` with no owner; both are removed |
| n | σ/2 = 2.5 | P (PM-5). Extra d owns a boundary stream at π if retained. `NucleonSpin.orientation_bill` gives π for a shared visit or 2π for distinct visits per refresh. The visit identity and net saving remain open |
| π⁰ | Two-cell upkeep inside the hold | `MesonLines.pion0_link_shortfall` excludes the direct binding eigenphase as its price, even granting both part budgets. `PionExecution.link_price_free` permits any per-refresh bill between zero and 2·upkeep when that budget is supplied, even for a faithful nine-colour trace. `pion0_colour_overrun` excludes an additional unit per non-refresh landing as the upkeep. The same nine keys index the charged reading. Only a distinct electric comparison can carry an additional price. `pion0_inventory_embedding_excluded` rules out the direct binding preparation under the inventory hypothesis. The row and conditional identity stand. |
| π⁰, π⁺ | −χσ + 1/14 | −χσ: C (PM-5 MAP intersection). 1/14: D (flip share = binding coupling, `pion_content_flip_coupling`) |
| K⁰ | −σ + Dσ − χ·π/14 | −σ, Dσ: P. χ·π/14: D as a coupling (`strangeExchangeBinding`); K⁰-only booking not derived |
| K⁺ | −σ + Dπ − 1/√2 − 9 | −σ, Dπ, −1/√2: P. −9: O (779c5f0f) |
| Λ | none | The neutron's `σ/2` belongs to its second light d, and Λ has one (`HadronTemplate.one_light_pair`). The cover that this d gave is carried by s in its own line (`same_cover`). The default row still copies it (`lambda_default_test`) |

### Rows against data

| Composite | Row | Data | Pull | Terms not D or C |
|---|---|---|---|---|
| p | 1836.152673444 | 1836.152673426(32) | +0.6σ | Toll legs, Margin divisor (S) |
| n | 1838.683662050 | 1838.683662000(740) | +0.1σ | Toll legs, Margin divisor (S); content σ/2 |
| π⁰ | 134.97701 MeV | 134.97680(50) | +0.4σ | none beyond the PM-5 readings |
| π⁺ | 139.570411 MeV | 139.570390(180) | +0.1σ | none beyond the PM-5 readings |
| K⁰ | 497.61241 MeV | 497.61100(1300) | +0.1σ | line cost; content −σ, Dσ; binding booking |
| K⁺ | 493.67624 MeV | 493.67700(1600) | −0.05σ | line cost; content −σ, Dπ, −1/√2; offset −9; binding |
| Λ, jobs that stay (`HadronTemplate.kept_mev`) | 1113.3510 MeV | 1115.683(6) | far | line cost. All of the miss is in the price of s |
| Λ, default copy | 1114.6285 MeV | 1115.683(6) | far | line cost; the content of a second d that is not there |

The pions use only derived terms and cited readings. The nucleons depend on three terms of size
≤ 0.25 (reference, Toll, Margin) and one content term each. The kaons carry five or six draft
terms, so their agreement with data is not yet a test.

## Spin: an unresolved joint record

`PairSubRecord.held_on_all_colours` accepts every candidate under a supplied colour-blind
readout. `held_states_need_levels` requires an injective encoding and gives a metadata
cardinality lower bound. Reading levels as lines reserves capacity; it does not fill them or
establish independent registers for overlapping pairs. The same `StateIdentity` result can
apply to a joint whole-held reading; a joint candidate space, update and demand must be supplied.

`CompositeTemplate.row` accepts an optional spin sector. `SpinFlip` uses
the same `withSpin` operation on isospin means. `delta_row_spin` links
the occupation and signed accounts. `environment_gap` gives the difference of the Σ and Ξ splittings as six times the difference of the mixed-pair unit prices under these weights.

`signed_baseline` separates a zero singlet phase from the signed price. For one strange constituent, two light-light pairs become light-strange. Relative to N, a gross projector reading with the current ratio r and unchanged non-spin work would shift both Λ and Σ by 6u(r−1), where u is the light-light unit price (`strange_baseline_shift`). No such rebasing is applied. The subtraction needs a funded comparison in each content.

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
d and its conjugate alike. `kaon_content` isolates the residual slope
under PM-5’s aligned and crossed totals. The −9 is the bookkeeping
consequence of treating the crossed total as inclusive. Neither the line
register nor closing orientations establish that ownership.

`PhysicalBridge.uniform_toll` prices the uniform boundary event
(334 favourable addresses), while `CorrectionsII.toll_formula` prices a probe.
For every positive leg count, `reflection_exceeds_cell` proves the unit-load
reflection series is strictly dearer than the cell Toll. The two prices cannot
be interchanged on identical unit loads. `margin_currency_iff` gives equality
of magnitudes only at provision P = Δj, hence 86 for p or 43 for n with the
stored divisors. At the full cone P = Δ² neither matches. The particle entry
adds provision and the composite entry subtracts a credit. The wire counts
alone select neither the currency nor the repair domains. For a neutral comparison, `NeutralCarriers.repaired_live_cannot_read`
and `NodeLaws.reference_drive_free` leave the drive open even at fixed
transmission. The ratio six still assumes common transmission and the banked allocation.

`pion_content` uses PM-5’s MAP intersection (one credit per boundary–wire incidence) and one symmetric flip per cycle. `ChannelShares.unitShare_symmetric` determines the individual share. The cardinality alone supplies neither event. The same flip share is the coupling of the derived light q q̄ binding (`HadronAction.PionExecution.openPairBinding`); `pion_content_flip_coupling` proves the content flip term and the binding coupling are one object, and `pion0_binding_holds_derived` removes the supplied binding from the π⁰ row. `pion0_inventory_row` matches the π⁰ refresh inventory to the row, and `pionPlus_interface_per_refresh_eq` bills the π⁺ line at `pion_charged_returns` (the nine colour returns less the loop load) with the local per-payload colour exchange in HadronAction `MesonInventory`. All nine returns are paid: the charged term is a held count (`MassHop.held_return_counts` counts the reference return), while `colourRefresh_registered_card` counts the eight registered transitions; tick placement enters no price (`Cycle.retiming_total`).

For the kaons, `kaon0_content_binding_coupling` identifies the `−χ·halfTurnShare` term with the derived strange-exchange coupling (`HadronAction.KaonExecution.strangeExchangeBinding`, `halfTurnShare = π/14 = CKM.s12`). `kaonPlus_interface_per_refresh_eq` bills K⁺'s line at the same nine charged returns less the loop load; `kaonPlusChargedTotal_lt_kaonPlusOverhead_refresh` proves that line alone is below `kaonPlusOverhead`, and `kaonPlus_charged_line_only_insufficient` proves a charged-only line cannot carry K⁺'s row with seven part lines within π. `kaon_content_owner_decomp` splits the kaon content difference into `D(σ−π)+1/√2` (`kaonContentResidual`), the charged-return term, and `−χ·J.re`.

**Kaon review result.** `KaonExecution.kaon_held_valid_returns` derives that K⁺'s held orientation and s̄ direction-register readings do not separate colour states, so the valid colour returns remain 9 and the charged term is unchanged. `kaon_content_eq_shared_add`, `kaon_rebooked_boundary_diff` and the change theorems re-book both rows with the shared binding and charge load and prove the consistent rows would shift K⁰/K⁺ rest by `kaon_rebooked_boundary0_change > 0` and `kaon_rebooked_boundaryPlus_change > 0` (old K⁰ 14.5512 → new 16.6810, old K⁺ 6.8483 → new 8.5403; masses unchanged in the committed definitions because the value change is not committed). `kaon_content_perLightD_eq`, `pion_content_perLightD` and `nucleon_content` give per-extra-light-d values ≈17.141, 0 and 2.5; no single rule is forced. The unconstrained proposed coefficients are `Dπ`, `−1/√2`, `Dσ`, `−σ`.

`nucleon_content`: the second light d of the neutron has the content `σ/2`, and the proton has none. PM-5 gives this;
no operation is found for it yet. The operation that is found is one more boundary stream, at `π` per refresh
(HadronAction `NucleonContent.u_to_d_stream_cost`), and `σ/2` is not `π` (`half_config_ne_stream_price`).
It is not a cost in ticks over all states: each joint routine of the proton gives one of the neutron with the same ticks
(HadronAction `JointRoutine.nucleon_ticks`), and at rest it is not either (`RestTotal.nucleon_rest`). It is not electric work, which makes the proton dearer (`ElectricSplit.proton_pays_more`).

**Kaon u→d split result (2026-12-20).** `HadronAction.KaonExecution.KaonIndex = Fin χ ⊕ Fin σ`
splits the seven line parts into χ = 2 constituent lines and σ = 5 s̄ register lines
(`kaon_lines_partition`, `kaonIndex_card_occupancy = mesonOccupancy 1`). Only the light
constituent line changes under u→d: one extra closing orientation = one boundary stream at
`streamPrice = π` (`kaon_u_to_d_light_only`, `kaon_u_to_d_only_light_line`); the s̄ already
covers both orientations (`sbar_already_covers_d_extra`), so no register line changes. The
derived local content is `π`, not the stored ≈16.69/16.70 slope; no value was changed. The gap
to recheck is in the shared terms/counts (binding `−χ·halfTurnShare`, charge load, hold, nine
charged returns) and the old free coefficients/residual. Old rows remain K⁰ ≈ 973.8032 m_e /
497.6124 MeV and K⁺ ≈ 966.1003 m_e / 493.6762 MeV; hypothetical shared-booking+`π` rows are
K⁰ ≈ 961.9338 m_e / 491.5472 MeV and K⁺ ≈ 967.79225 m_e / 494.54082 MeV (not committed).

`margin_domains` checks PM-5’s one neutral domain and χ charged boundary domains. `ProtocolToll.identical_channels` gives −1/3 for three equal position channels. No circuit theorem identifies those wires with independent Margin repairs. Keep the historical coefficient scan.

**Subsystems and pillars** (as in ParticleConstants `RowTemplate`):

| Subsystem | Nucleon term | Pillar | State |
| --- | --- | --- | --- |
| A. Capacity Partitioning | hold Δ² (closed) or χ + σℓ/2 cells (open) | Capacity | Derived from the parts (HadronAction `Closes`, `ClosedHold`) |
| B. Reversible Encoding | colour and spin record | Map | `withSpin` applies the pair reading once relative to N or π. `spin_anchor` leaves their rows unchanged |
| C. Impedance Matching | reference −1/D | Rule-1 credit | Symmetric share derived; funding open |
| C. Impedance Matching | covering −πD | Protocol | Pair amount derived (`residual_is_pair_run`). Gross baseline open |
| C. Impedance Matching | binding: n · tollTerm − marginTerm / j | Toll, Margin | Selected legs agree with cited readings (`nucleon_binding_legs`: position wires 3, plus boundary wires 2 when charged); Margin divisor open (data-selected 2, 1) |
| C. Impedance Matching | charged term: one electron unit per valid colour return of the electric reading | Rule-1 hold (state identity) | In the row for every charged composite (`chargedReturns`: p 1, π⁺ 9, K⁺ 9; `pion_charged_returns`) |
| C. Impedance Matching | charge load −α(σ−χ)/χ (open), −α(D + 1/D) (p) | charge load | Cited PM-5 readings |
| C. Impedance Matching | content: σ/2 (n), meson terms | content | Named; stored per extra light d: π 0, N 3.5, K 16.69; local kaon light-line operation is π (not the stored 16.69) |

Before this review `NucleonLedger` listed the reference and covering under Encoding and the
binding under Capacity; the particle rows book all of them in C.

**What carries real structure.** The closure switch, the hold, the covering and the reference
share come from the parts. `SpinFlip` prices eight baryons and five mesons from N and π with one
pair rule (Λ −0.15%, Σ −0.41%, Σ* +0.21%, Ξ +1.11%, Δ +1.42%). `ColemanGlashow` shows that any
one-body plus pairwise rule passes the Coleman–Glashow test, so that test cannot choose among them.

**What is per-hadron.** The meson content terms (−χσ, the chiral leak, −σ, Dσ, Dπ, −1/√2, the
kaon's −9 offset), the neutron content σ/2 and the nucleon Margin divisor.
The charged term and binding legs use shared readings. The remaining workload assumptions are listed in TODO §1.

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
establishes which interface the line-bearing singlet maintains.

The consolidation changes no exported mass, strange-step coefficient, magnetic
core value or Delta increment. It corrects demand allocations, removes a duplicate spin count
and marks unproved identifications. All experimental comparisons and structural counterexamples
belong in `tools/` or `e8p`, not in new source constants.
