# HadronAction — checked declarations and physical obligations

HadronAction is the composite's own execution: what the parts, the binding and the whole do, before
any mass is booked. Masses and spectrum are in [HadronConstants](../HadronConstants/OVERVIEW.md).
Open work is in [TODO](TODO.md).

| Module | Checked content | Additional physical obligation |
|---|---|---|
| `ElectricReader` | `quark_balance`, `meson_read_tie`, `shell_reading`, `shell_discount` | local electric registration and its payer |
| `LightContent` | unsigned light d and conjugate count across the catalogue | content price |
| `HadronForm` | catalogue switches (`Closes`, `Charged`, `lineParts`, signed `downContent`), cover returns and the pair-run identity, support dimension of closed/open holds | physical closure, half-step service and ledger allocation |
| `ClosedHold` | `admitted_covers`, bounded `regulates_forced`, cone cardinality | physical displacement law and owned surface; zero flux alone is insufficient |
| `PionExecution` | open-cover obstruction (`open_cover_not_coherent`, `pion0_cover_not_coherent`), derived light open q q̄ binding (`openPairBinding`, coherent; coupling `ChannelShares.unitShare`), two-part common clock, induced π⁰ whole (`pion0_linked`, `pion0_pillars`) and persistence (`pion0_persists`) | PM-5 one symmetric flip per cycle; K strange service word |
| `PionLink` | π⁰ direct gate test. The open binding acts on the endpoint index at each wall after the local ticks. The reversible per-payload exchange uses the completed left tick. `colour_orbit` tracks the nine-level metadata for any itinerary. `binding_mode` gives the relative phase, `joint_mode` gives the product mode for equal intrinsic generators, and `equal_start_obstruction` excludes nonzero equal amplitudes from the binding generator's eigenvectors. | see `PionMaintenance` |
| `PairExchange` | On three spin bits the equal pair sum is 3/2 times identity plus 3/2 times the symmetric projector. `angle_levels` gives multipliers z and z² for z = exp(−3iθ/2). `singlet_phase` returns the ray with z, so exact singlet return in `BaryonTick` applies only after removing the common phase. `serial_defect` excludes a nontrivial fixed equal pulse on each pair once under spin-only permutation covariance. | Establish the generator, strength and absolute phase against the part clock. The colour transposition sign holds at every strength. |
| `BaryonTick` | Both candidate gates preserve ε and the nucleons. Under singlet return for overlapping pairs and scalar action on symmetric spins, `action_from_probe` fixes the aligned multiplier to 1 + 3⟨↓↑↑∣U∣↑↑↓⟩. `permutation_rigidity` forces identity for phased permutations with a common final auxiliary state. | Determine the occupied binding matrix element. The cover marker permutes ports. Colour acts on a separate factor. Neither specifies a coherent spin mixer. |
| `ExchangePhase` | A spin exchange returns a spin-0 pair, which fixes its sign and reverses every aligned pair (`exchange_sign`). A reversal is `π` on one line (`reversal_phase`), so one exchange per tick costs one line per refresh (`exchange_refresh`) and a light flip costs 3 lines in a baryon and 9 in a meson (`flip_price`). Requires aligned reversal on every tick (`full_line_iff`) and additive return phases (`additive_returns`). A scheduled gate can act trivially on spin (`gated_exchange`), and colour components can share one sign (`colour_components`). | |
| `PionMaintenance` | `colourTour` visits the nine pairs on ticks 1–9 in any order, then holds to tick 43. This is a witness schedule. `link_landings` counts eight registrations plus the refresh landing. `same_colour_keys` identifies the π⁺ keys. `link_balance` gives Map balance at the hold. `link_price_free` realizes every funded demand with the same injective nine-position read and clock. `occupied_obstruction` excludes direct preparation even for distinct equal-energy parameters. | Pion upkeep |
| `MesonInventory` | π⁰ refresh inventory (`pion0Cycle`, `pion0_inventory`: 2 mode visits per tick, binding account, empty interface account); π⁺ execution on the same parts/binding plus one interface line (`pionPlusExecution`, `pionPlus_linked`, `pionPlus_pillars`, `pionPlus_persists`); line billing and clock preservation (`lineCycle_*`); nine-colour-return local update (`colourRefreshWord`, `colourRefresh_registered_card`, `colourReturnCycle_fits`, `colourReturnCycle_slots_at_least_three`) | timing slots of the nine returns and whether the refresh landing is the ninth paid return or the refresh event |
| `KaonExecution` | seven-line K⁺ and K⁰ executions on `KaonIndex = Fin χ ⊕ Fin σ` (`kaonPlusExecution`, `kaon0Execution`: `lineExecution` on `lineClock`, induced whole, pillars, persistence; `kaon_lines_partition`, `kaonIndex_card_occupancy = mesonOccupancy 1`); derived strange-exchange binding (`strangeExchangeBinding`, coupling `ChannelShares.halfTurnShare = CKM.s12`, coherent); kaon refresh inventory and interface-line account (`kaonCycle`, `kaonPartVisits`, `kaonBindingOps`, `kaonInterfaceOps`); held-reading valid-return derivation (`kaon_held_valid_returns`: orientation and s̄ direction register do not separate colour; still 9 colour returns); u→d owner (`kaon_u_to_d_light_only`: only the light constituent line changes, one stream at `π`; s̄ covers both orientations already so register lines unchanged) | shared binding/charge-load/hold/charged-return recheck for the 16.70 gap; s̄ direction-register local service word; Λ |
| `NucleonInterface` | conditional cone allocation, phase partition and capacity bound; label identities; zero-incident transfer | light parameters, capacity and rest calibration |
| `InterfaceBilling` | bounded-debt phase bill, sharp line capacity and clock-preserving interface visits | independent lines and local service realization |
| `NucleonInventory` | mode and cover steps, ranked local attribution and partition | stream synchronization, extra service word and prices |
| `EventPassages` | owner/constituent passage counts and conditional event probabilities | physical crossing admission and independent weights |
| `NucleonGross` | assembled stationary book, owner-local updates, cone timing and integral-price obstruction | service decomposition of a line visit |
| `NucleonAllocation` | lower bound on every occupied line, electric split, refresh-scale u→d feasibility and cancellation | incremental service prices |
| `NucleonOperations` | conditional reference and cover funding, binding headroom, line updates and debt, support coverage, registration and relative orientation | actual service word, baseline reuse, displacement and error model |
| `JointRoutine` | The parts on one clock with the total kept. u and d are mirror images in time, so no count of ticks over all states tells p from n (`mirror`, `nucleon_ticks`). A pion can have the total zero and a kaon can not (`pion_zero`, `kaon_not_zero`) | the price of a total that can not close; what tells n from p |
| `ElectricSplit` | Electric work of p against n. The current of a joint step is the same (`proton_current`, `neutron_current`). At rest p pays more, for each cost that is a square (`rest_difference`, `proton_pays_more`). So electricity does not pay `σ/2` of n | the source that makes d dearer than u in a whole |
| `RestTotal` | Each light part has one rest packet: `+2` along time for d and e, `−2` for u and ν. So the total of a nucleon at rest is forced: `−2` for p and `+2` for n (`nucleon_rest`), mirror images with the same ticks. The decay of the neutron keeps it (`decay_keeps`) | a whole with s, which has no rest packet |
| `OddQuark` | Each hop of d to the right steps the clock on by one or not at all, and each hop of u back by one or not at all (`one_way`). Summed over the five directions this is `σ/2` for d and `−σ/2` for u, and `σ` for s. **If a step back is no credit, d pays `σ/2` and u nothing**, by each hop as by the sum (`no_credit`). **There and back no price tells u from d** (`there_and_back`). One u and one d can hop together with the total and the clock kept (`pair_hops`), three quarks can not (`three_not_kept`): so one quark of a nucleon is odd | why the pair of walls is read one way; the same weight for the five directions |
| `ClockReserve` | **A reserve tells d from u where no price for a step does.** d goes ahead of the clock on the way out and comes back, u falls behind and catches up. If nothing may be owed to the clock, the neutron holds `σ/2` and the proton nothing (`reserve`, `nucleon`). One bit is put in: a refresh starts at the left wall (`other_wall`). **It does not carry over to wholes with an s**: there it breaks the sum rule of Coleman and Glashow by `σ/2` (`not_for_strange`) | why it would hold for light quarks alone |
| `FieldPillars` | **The electric field of the three charges, by its six pillars.** The proton pays half of a unit charge and the neutron nothing, if all are at one place (`together`), and the proton pays more at each shape (`between`). With `σ` for a unit charge, hops and field give the contents `0` and `σ/2` of both rows (`content`). `α` times the room of a closed whole is no small number (`no_small`). By number `1.35` MeV for `1.28` (`tools/nucleon_field.py`) | that a unit charge costs `σ`; the magnetic part |
| `PriceOut` | **What the price of a link decides.** With links far smaller than the whole, nothing: hops and line cost the same at the least bill (`balance`), and the bill times the size is one number for each price (`any_price`). With a whole about a link wide the price is read, and rate and inertia meet at one of them (`meets`). By number this gives `3.83` for the mass times the size | that the total has the two sides that `meets` asks for; how the readers fall when links are put together |
| `VacuumRoom` | **How far the filled waves give way to a whole.** What is moved is at most the cost over the gap (`finite`), far places are not touched together (`near`), and a whole costs at least the gap for each colour (`least_cost`). No size of a lattice is in this. By number one part in a thousand of a wave is moved | the gap; a vacuum at rest in its own bill |
| `AnyBaryon` | **The pillars of the nucleon for any three quarks.** The three are one held record, of whatever kinds they are (`held`). The field reads the squares of the charges and the whole charge (`bill_is`), and at one place only the whole charge (`together`). With the hops this gives the steps of the four Δ (`delta`) | the price of a flip, the price of an s; the four Δ are not in order by hand |
| `PairPillars` | **The same for a quark and an antiquark**, so for pions and kaons (`held`). The start costs less than one link (`start_small`). A neutral pair pays only for being apart (`neutral`), and a charged one half of a unit (`charged`) | the zero of the total, since a pair holds no cone; `1.3` MeV for the `4.6` of the pions |
| `TurnedVacuum` | **A small turn of the hold is a pair with no colour and no spin** (`is_a_pair`, `no_spin`). A turn alike at all places costs no line (`lines_same`), so all it costs is in the hold (`only_hold`) | that the lightest pair is this one; the even part of a hop, which makes it dear on E8 |
| `FilledWaves` | **The filled waves as a system**: the room, the hold with its angle, and a turn of it, which is the pion. A turn costs the own hold times the size of the hold times `1 − cos`, exactly and at each strength of the lines (`turn_price`). With no own hold all angles cost the same (`alike`). So the pion measures the size of the hold. By number a quark in a nucleon then has the join `0.51` to `0.59`, with nothing of a nucleon put in (`tools/vacuum_hold.py`) | how lines make this hold: they give one part in 15; what makes a quark stiffer in a nucleon |
| `TurnSpeed` | **A turn that differs from place to place.** A line does not see it (`lines_blind`), so only the hops pay for a slope (`only_hops`). A wave of turns keeps the speed of light exactly if its stiffness for place is at most the one for time (`limit`), and has the common speed exactly if they are one number (`one_number`). By number a line that acts at once breaks this by a factor of nearly five (`tools/vacuum_speed.py`) |
| `EvenSplit` | **The join is an angle between hold and motion, and the pace of the own clock of a quark** (`angle`). A whole at rest has half of its bill in motion. If what a line costs is hold, and all quarks are alike, `J = 1/√2` with no strength in it (`even`). By number `0.73` to `0.83` for more real shapes (`tools/nucleon_line_hold.py`) | if a line is hold for the quark at its end, or only a price for a place |
| `WideJoin` | **The join of a quark if a nucleon is very many links wide is one number, the same for each price of a line** (`pure`). By number it is `0.19`, or `0.25` with the motion of the middle taken out (`tools/nucleon_wide.py`), and `0.715` is asked for. A bill that reads only places has no price for a flip (`no_flip`). With the write of the spin `J` can be right, and then the gap to the Δ is too small | the strength of colour at the size of a nucleon |
| `HeldNucleon` | **The nucleon as one held record.** Each part passes the test of `HeldRecord` (`part_held`, `slot_held`). Three quarks with their own colours are no whole (`no_whole`). The singlet is held against each split of its colours (`singlet_held`), and so is the whole nucleon, exactly if there is an exchange of colours (`nucleon_held`, `needs_exchange`) | the strength of the exchange, and so the rate |
| `SpinRate` | **The spin exchange of a nucleon is a rate, and no visit.** It repairs nothing (`restores_nothing`): a nucleon gets one phase from it. No set of whole visits of the interface costs `9/2` lines (`no_whole_visits`), and the visits can not make the exchanges of two pairs (`no_read`). As a term of the total it adds up for all pairs, also for pairs that share a quark (`rate_adds`). It says what the Δ costs more, and not what is in the row. Proved given that the step is the pulse of one total |
| `ColourSpin` | **Colour and spin of a pair are two terms.** One term could hold the nucleon and give its spin gap too (`with_walls`), and so can two (`separate`). They differ in one entry: do the colours change and the spins stay (`distinguish`)? One root of E8 can not change both, since a change of colour has the whole length of a root (`no_joint_root`). Then the one term has no strength (`one_term_is_none`). A quark that changes its colour alone moves the clock, and a pair does not (`only_in_pairs`). Proved given that each quark of an exchange takes one root |
| `CommonRate` | **The zero of the total says nothing** (`any_rate`, `gap_stays`). For each `c` that is not zero there is a total with the same differences and the rate `1849` (`closes`). So the cone selects no term and no strength. It is an account of room. **At one place `c` says nothing either:** if no colour goes out, only the singlet is there (`only_singlet`), and `c` is a part of the common rate (`colour_is_common`) |
| `Orbit` | **The links hold the three quarks in one place, and no exchange does.** A quark `d` shells away costs `d · 171/172` or more in a refresh (`separated`, proved given the law of Gauss and the floor of `ColourConfinement`). The size depends on one ratio, the price of a link over the price of a hop (by number, `tools/quark_orbit.py`) |
| `ProtonNeutron` | **One total for uud and udd.** The hops of d are the hops of u back, with the axis of time turned, each as often (`same_hops`). So there and back they are one matrix, for each price of the ticks (`hops_alike`). Colours and spins are alike too (`slices`). The walls differ by d less u (`wall_gap`). The electric field makes the proton dearer, by the like quarks only (`contrast`), and also if the two have different orbits (`relaxed_bound`, proved given a field of charges at rest) |
| `Together` | **The price of a flip and the price of a link do not go together in one total**, if the three quarks are at one place. They stay there only if the link costs `3/2` flips or more (`together_iff`). The link costs `4.7` for a step (`E8Action.ColourLine`), and `3/2` flips cost `9/2 π` (`not_together`). Then the least nucleon is a pair with spin zero and a third quark one link away, and the gap to the Δ is one link (`gap_changes`). One pulse can not tell a rate of three lines from one line (`same_step`) |
| `ReturnRate` | **A flip is not three lines, and a hop that is blind to the spin gives no gap from the nucleon to the Δ** (`blind`). The nucleon as a whole could tell one line from three (`collective`). With the hop in it the gap is `2.36` for a tick at one line for a flip and `3.35` at three, and not `14.1` (by number, `tools/three_quarks.py`) |
| `SpinRoom` | **The hop can not give `9/2` lines if light goes one hop in a tick**, in no order and at no strength of the links. The part of the hop that sees the spin brings the nucleon and the Δ apart by `12.7` for a tick at most (`apart`, `mean_le`, `too_small`), and the row has `14.1`. Given that the rest is blind to the spin. More hops in a tick lift the bound (`needs`). They do not mend a gap that is too small: the gap times the size does not depend on them, if a triangle is read once for each hop (`no_pace`), and the rows ask for `1.32` (`row_product`) |
| `TotalPillars` | **The six pillars of the nucleon in its total.** It is held against together and apart (`held_place`), the links read a departure (`read`), the mean number of links is under `1.47` at all times with no top put in (`few_links`, `start_small`, `one_quark`), and far is rare (`far_is_rare`). The size of the bill is open: the zero of the total is free, and only a whole that moves fixes it (`zero_from_motion`). Proved given that the bill of the hops is not negative |
| `AxialRoom` | The axial count is `5/3` less a sum of squares, if the places of the quarks go together with spin and kind (`deficit`). It is `5/3` only for a common wave (`saturated`) |
| `NucleonContent` | u→d closing orientation and boundary-stream increment (`runStreams_cards`, `u_to_d_stream_increment_card`, `u_to_d_stream_cost` = `π`); rest-slot gain 2→4 | identifying the nucleon's symbolic stream bill with the boundary price `π`; a PM-5 half-support allocation if the stored `(σ+χ)/2` content is retained |

The execution exposes switches and cover returns. The prices for the hold,
line parts and covering live in [CompositeTemplate](../HadronConstants/CompositeTemplate.lean).

## What the composite frame actually supplies

`PersistenceMechanics.Execution.CompositeExecution` contains admitted part executions, a binding
Protocol, an interface and a separate whole execution. Parts may be multi-line; the structure
does not bound each intake by pi. `slack_le` and `own_capacity_needed` are one-line special cases.
`slack_le_budgets` and `own_capacity_needed_budgets` use the sum of arbitrary part intake budgets.
`total_demand_le_capacity` states the exact account: part demands plus additional interface
work fit total part intake plus interface capacity.

The generic `nucleon` retains the arbitrary whole used for transition allocations.
The catalogue construction `slotNucleon` uses `CompositeExecution.ofCoarse`.
Its state, start and update come from the three slot clocks. The rest
Protocol detuning and phase remain parameters of the read model.

The support tier in ParticleConstants, "line", is distinct from one principal-phase line. Under the additional
identification theta = ParticleConstants row / Delta, the strange, charm and bottom rows exceed one line.
ParticleConstants `ReadoutScale` preserves common-scale colour ratios; colour isolation does not prove that
constituent work vanishes or that an external probe must read M/3.

`NucleonInterface.slot_catalogue` identifies the ordered colour slots with
the composite used for closure. `slotNucleon` uses one mass and motion per
quark type. The general allocation still serves `NeutronTransition`.

## What the parts derive for the whole (review 2026-12-18)

| Pillar | Derived from the parts | Still an input |
|---|---|---|
| Capacity | `Closes` from the quarks' closing orientations; closed holds an area (Δ² cone), open holds lines (`ClosedHold`, `closed_hold_card`); Δ phase per tick (`nucleon_phase`); interface capacity above 10π (`nucleon_binding_capacity`) | Capacity value, part masses |
| Map | Triality readable for three parts, not one (`three_parts_total_readable`); a single closed port holds no absolute orientation (`heldReading_forced`); cover returns 2 closed, 1 open | Drift and tolerance of the whole |
| Protocol | Closed: coherent cover binding (`coverBinding_coherent`; used by `closed_nucleon_persists`, `proton_neutron_persist_at_rest`). Open light q q̄: derived coupled binding `openPairBinding` (`openPairBinding_coherent`), coupling the symmetric flip share `ChannelShares.unitShare`; the same object as the content flip (`pion_content_flip_coupling`); −πD is the ud pair's run (`residual_is_pair_run`) | PM-5 one symmetric flip per cycle; nucleon overhead and strange-meson binding service |
| Margin / interface | Zero incident colour flux admissible (`no_flux_admissible`); a charged proton's flux shells have no cost floor (`proton_flux_no_floor`); the whole at rest is viable in its site cell (`slot_pillars`) | Boundary response |
| Toll | An event on a coloured part moves two records: G² (`EventPassages`); the whole at rest has a one-tick floor (`slot_pillars`) | Which registered wire landings carry Toll |
| Governor | The rest reading has gain one under the unitary Protocol (`slot_pillars`, `UnitaryPillars.feedback_governor`) | None at rest |

`slot_time` proves synchronization on the orbit. `clock_step` advances
the minimum by one even off the orbit. `clock_lumpable`, `clock_onto` and
`clock_time` supply the update and trace for `slot_linked`. The latter
certifies `WholeLinked`. The static electric and triality labels do not
vary along the clock orbit. `proton_neutron_persist_at_rest` needs the
one-line bounds, capacity, reserve and rest-model calibration.

`nucleon_phase_partition` holds by construction: the interface overhead is defined as
`max 0 (Δ − Σ part demand)`. It records the booking; it carries no physics.

## Nucleon whole: pillar and operational-action map

Here `w` denotes the induced rest whole. The open column concerns extension beyond this reading.

| Whole pillar | In-Lean slot / necessity | Cited reading; open physical object |
| --- | --- | --- |
| Capacity | `w.model.intake`, `demand`, `reserve_step`; `whole_pillars` | Three occupied mode advances plus H = 43−S. Stationary line debt vanishes under this partition. Corrected-row intake and reserve policy open |
| Margin | `viable`, `radius`, `trace.position`; `whole_pillars` | `closed_coverage` checks the specified displacements. Collective neighbourhood and surface ownership open |
| Map | `reference`, `recordBound`, `mapGain`, `drift`, `record_step` | Common reversal preserves XOR. `restore_right` fixes the rewrite given a trusted left port and target. Error signal, ports and tolerance open |
| Protocol | `w.model.protocol`, coherence in `w.Persists` | One-marker reversal at the turn. Coupling of this stream to the occupied modes open |
| Toll | `tollFloor`, `AllowedDurations`; `whole_pillars` | `clock_registrations` gives 43 clock advances. `cover_registrations` gives 43 directed or 42 site landings. Wire prices open |
| Governor | `gain`, `capped`, `feedbackBound`, `feedback_step` | Unitary rest update preserves amplitude norm, gain one. A moving feedback observable remains open |

| Interface rule | In-Lean conditional instance | Open physical identification |
| --- | --- | --- |
| Capacity partitioning | `nucleon_phase_partition`, `total_demand_le_capacity`: part plus additional interface demand | Cone phase vs final ledger, whole work and complete primitive ownership |
| Reversible encoding | Relative labels, `reads_up_to_shift`, invariant three-part triality. `NucleonSpin` reads the joint spin on the carrier bits. | Paid spin service and restoration schedule |
| Impedance matching | `no_flux_admissible` at incident zero | Boundary response/price and the named proton/neutron coefficients |

In the AxialCount orbital, `exchange_return` and `shared_endpoint` test reversible, overlapping spin exchanges. The sum of triplet projectors reads 3/2 on p and n and 3 on the aligned Δ witness. The passive whole adds no operation. A separately maintained link copy would require its own evidence. `same_visits` varies one account's work without moving a visit. `orientation_bill` counts distinct landings for the two spin inputs.

## Operations in one rest refresh

`NucleonInventory.Gross.book` specializes the existing inventory at τ = 1/43.
The clock starts at the incoming marker. Tick t runs the following work
for both catalogues. The charge and flavour labels come from `Nucleon.content`.

| Owner | Local update on t = 0,…,42 | Visits per refresh | Price per visit |
|---|---|---:|---|
| Part i | `slotParts` tick on its clock and light mode | 43 each, 129 total | light energy / 43 |
| Binding | one directed port step, marker turn at t = 0 | 43 | 0 incremental under fixed intake |
| Interface | line j rotates its occupied amplitude by exp(−i fⱼ), leaving the other ten fixed | 473 | fⱼ, at most π |
| Induced whole | read the minimum completed clock | 0 paid | 0 |

`Gross.update` acts on the state selected by the book's owner. `part_step`,
`marker_step` and `line_step` check the updates. `exists_for` uses `line_fit`
for the admitted part range. `joint_witness` checks consistency for both
catalogues with one set of parameters. Neither the parameters nor the split
are selected. The coupled marker traversal is synchronized by the existing
cover reading. Scalar interface modes witness feasibility and have no
specified electric, reference or spin payload.

`per_tick` and `refresh` price 645 updates at 43 units per tick and 1849
per cycle. `fractional_visit` rules out decomposing every visit into a
whole number of unit charges. Eleven integer prices at most π would leave
at least ten units for three parts of total capacity 3π. `owner_obstruction`
rules out a whole unit visit on the interface and a paid traversal on the
binding. No tag permutation supplies either. The gross price can still
contain shared work at finer resolution.

**Timing check.** `Localization.areaCone` embeds the one-dimensional cone.
`PersistenceCounts.slice_card` gives 2t+1 points at time t. `Gross.slice_test`
shows agreement with the stationary price only at t = 21. The last slice
has 85 points, while `SubstrateSchedule.refresh_counts` gives 32 active
services across the entire 43-slot refresh. `SpacetimeProgram.box_one`
counts the envelope. None of these counts supplies a carrier update per
point. If credits can be banked, `Gross.prepaid` gives the balance after k
ticks as 43k−k², peaking at 462 for k = 21,22 and closing at 43. This
conditional buffer is separate from the scalar modes' unused reserve.

**Next bridge.** `OperationalBilling.Cycle.workAt_realized` requires a
bijection preserving each slot and price. It cannot split a visit. First
give each visit an owner-local word whose updates compose to that visit
and whose prices sum to its phase. Then apply the bijection test at the
finer resolution. In
particular, shared updates must be checked on their full state, since the
common clock and the singlet projection erase that distinction.

`NucleonInventory.core` prices each of the three mode visits per tick
at its occupied phase, as for the electron. `ModeRecord.recordBooking_eq`
remains the comparison-flag reading and is never added to phase work. The marker-origin stream reading
adds 43 steps with symbolic nonnegative prices. `cover_word` proves one
reversal at tick zero on that traversal. A change of origin moves the turn.

`stage_local` serializes the independent slots in any rank order.
`classification` marks only the last slot per tick as advancing the
minimum clock. Which slot is last is a reporting choice. Stream operations
and separately evidenced tuple-preserving services leave that clock alone.
`inventory` partitions the bill and attributes the advancing slice to
local accounts. A passive readout gets no additional bill.

**Gross and net work.** `no_whole_offset` fixes the signed residual against the
same inventory to zero. Even applying configuration subsumption to the two cover
returns gives zero extra existence cost for both nucleons (`cover_existence`).
The singlet's sole valid colour return is a refresh landing (`singlet_landings`).
Its electric hold can still require work. Neither result identifies a previously paid
electric operation to cancel, so the p offset and n half-support price stay open.

`reference_funding` tests a one-event interface baseline on the 43-tick clock.
Four interchangeable claims exhaust that event exactly at 1/D each. Three
constituents alone would distribute only 3/4 at that price. `covering_removed`
compares the same inventory with and without two independently paid traversals
of both streams at π each. The difference is −πD for every placement. Both
baselines require evidence that the gross work exists and is reused.

**Interface phase.** `interfaceLines` supplies one interface-owned
visit per line per tick. `interface_preserves` classifies each as preserving
the slot clock. Under linked bounded interface debt, `interface_service`
fixes their average work and, for stationary prices, every tick.
`owned_cone` gives 43 plus any separately paid stream price. A fixed
cone therefore requires stream service to be shared or free of additional
phase cost. It does not identify the final corrected mass with the cone.

For occupied part sum S, the least feasible number is ⌈(43−S)/π⌉
(`line_fit`, `line_range`). It lies between 11 and 14. Eleven suffice
exactly when S ≥ 43−11π. Equal splitting witnesses capacity only.
With common u,d phases each is at least (43−12π)/2 and their difference
is at most (14π−43)/2 in magnitude (`shared_part_floor`). `local_line` realizes
each feasible f by a scalar mode rotation exp(−if) with reserve increment π−f.
`line_debt` computes zero debt from those reserves when the split sums to H.
This witnesses feasibility for any such split. `binding_headroom` leaves zero
extra marker price at fixed cone intake. No service-to-line assignment follows.

**Which services fit.** All eleven lines are required even before assigning a
charged word. Each stationary visit costs at least 43−13π > 2
(`occupied_line_floor`). A unit electric or reference visit cannot be an entire
such visit. Any single line can absorb a one-event component on any tick, or
none, at unchanged total (`electric_split`). This leaves the electric refresh
reuse question open. Counting additional colour landings alone would count
eight for the pion, whereas the held word includes refresh. The charm area
likewise pays for holding a configuration even with one valid return.

The difference bound on u and d is **per tick**. The added stream is π
**per refresh**. Even two copies fit the part-phase bound simultaneously
for both nucleons (`stream_split_fits`). This is a capacity witness only.
Moving x into the part bill takes exactly x out of interface work on a fixed
cone (`cone_reallocation`). A net content term therefore needs a change
in the work outside that partition or a change in which gross work is reused.

**What the clock remembers.** A held two-direction observation factors through
XOR (`joint_held_iff`). A unilateral error survives synchronous reversal
(`relative_error`). Two ports and an error source must be identified before
using that bit as the whole Map. `rest_and_motion` separates the fixed site
from an arbitrary time-indexed trajectory, which can always be read from the clock.

**Local service realization.** The nucleon execution provides a scalar overhead
and a static label vector. `Cycle.retiming_total` preserves a scalar bill
under arbitrary retiming. For the pions, `MesonInventory` supplies the π⁰
refresh cycle and the π⁺ one-line cycle: the line's local update is the
per-payload colour exchange (`ColourReturns.perPayload`), which reaches all
nine valid returns (`per_payload_reaches_all`, `PairSubRecord.quark_antiquark_held_on_nine`).
`colourRefreshWord` has nine distinct landings; `TickRegistration.registered`
counts the eight non-refresh landings (the landing on the refresh state is the
refresh event). The nine events fit one line's `π`-per-tick bound on three
ticks, three per tick (`colourReturnCycle_fits`); total work above `2π` forbids
one or two ticks (`colourReturnCycle_slots_at_least_three`). The ninth return is
paid: the charged term is a held count, and `MassHop.held_return_counts` counts the
reference return; the tick placement enters no price (`Cycle.retiming_total`). K uses the seven-line `lineExecution` on `KaonIndex = Fin χ ⊕ Fin σ` (two colour-singlet
constituent lines + five s̄ direction-register lines) and the strange-exchange binding
`strangeExchangeBinding` (half-turn share `π/14`); its inventory has seven split line owners, a
binding owner and one interface line. The K⁺ charged line alone cannot carry `kaonPlusOverhead`.
Under u→d only the light constituent line changes (`kaon_u_to_d_light_only`,
`kaon_u_to_d_only_light_line`): one extra closing orientation = one boundary stream priced `π`
per refresh. The s̄ already covers both orientations, so d's extra orientation reaches no
register line. This local `π` differs from the stored ~16.69/16.70 slope; no values changed.
The shared binding/charge-load/hold/charged-return terms listed in HadronConstants TODO must be
rechecked for the gap, while the repair domains, Toll currency and independent pair-spin
ownership remain open. `kaon_held_valid_returns` still gives nine charged returns.

## Numbers to keep in view

- Literal K = 1849 cone points at c = tollTerm per tick gives 0.000509644 per tick, against the
  proton ledger phase 42.701225: the cone count is not the operation inventory.
- The proton and neutron ledgers occupy 13.59 and 13.61 line equivalents of 14 πΔ lines per
  refresh (headroom 55.1 and 52.6 electron units). The Δ ledger is 18.09 lines of 19. These are
  reservation gaps, not a derived reserve.
- `pion0_phase_partition` books the π⁰ mass once, with overhead 2·upkeep/Δ.

