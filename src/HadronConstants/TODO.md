# HadronConstants — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

## The three systems and their pillars

A composite is three systems: **A** the room that it holds, **B** the record in it, **C** the interface. Work one pillar at a time ([AGENTS](../../AGENTS.md#how-to-solve-a-system)). *Closed* means proved or proved given a cited reading.

| | A. Room | B. Record | C. Interface |
| --- | --- | --- | --- |
| **Nucleon** (`ThreeSystems`) | All six closed, given that a closed whole holds its cone | Five closed. **Protocol: the price of a flip** | Protocol, Map, Governor closed. Toll and Margin closed given one switch. **Capacity: the content `σ/2`** |
| **Pion** | All six closed: two cells, and each has the six terms of a minimal defect | Five closed. **Protocol: the price of a flip** | All closed (`Content.pion_content`, nine returns, charge load) |
| **Kaon, Λ** | **Capacity: the line of s** | As above | **Capacity: the content**, five draft terms for the kaons |

So three things are left for all composites:
1. **What a strange part costs a whole.** It is the Capacity of A and most of C for each whole with an s. **It is one cost, about `347`, in mesons and in baryons, if the spins are taken out** (`StrangeCost.one_cost`). The rows of the kaons have a second step in A that belongs to the spins, in B. There are two rows for a kaon now, `CompositeTemplate.row` and `SpinFlip.meson`. Keep the second form, and find why it is `30` too low: the price of a flip of a light pair in a meson. For the `347` two forms are within its error, `2 D Δ + π` and `(σ/2) α⁻¹ + 4π − 8`, so the data can not choose. The s is a system by itself, one layer below: make its six pillars first (`ParticleAction.QuarkRoutine`, `StrangeLine`, `HadronAction.KaonExecution`), and then ask what the whole adds. No row is to be tuned.
2. **The price of a flip** (B). Waits on the size of a nucleon ([HadronAction](../HadronAction/TODO.md)).
3. **The content of the neutron** (C). **It is no single cost** (`IsospinSteps`). A d in place of a u is `σ`, as the hops of `HadronAction.OddQuark` say, and the charge of the proton takes `σ/2` of it back. With the price of a spin the same `σ` then gives `Σ⁻ − Σ⁺` and `Ξ⁻ − Ξ⁰` within the errors, with no new number. The electric part has a system of its own, the field of the three charges (`HadronAction.FieldPillars`). Five of its pillars are closed. **Toll is left: that a unit charge at one place costs `σ`.** By number the field gives `1.35` MeV for the `1.28` of `σ/2`, with nothing fitted (`tools/nucleon_field.py`), so the source is the right one and the exact number is open. A lead: a link with one unit costs half an event (`E8Action.LinkPillars.least_toll`), and there are `σ` ways. Open too: why the `σ` of the quarks stands after the spin has its share, and the `0.5` MeV that the field takes from `Σ⁻ − Σ⁺` when the quarks are apart.

## The proton and the neutron all the way through

| Step | Proton | Neutron | What is left |
| --- | --- | --- | --- |
| Action (`HadronAction.TotalPillars`) | Six of six | Six of six | The six are how a nucleon holds. The size of its link is a number of another system, the link (`E8Action.LinkPillars`, `E8Transitions.Readers`). A test: the inertia of a whole that moves |
| Constants (`ThreeSystems`) | All three systems | All but one entry | The electric part of the content, `σ/2` in the proton |
| Transition (`HadronTransitions.NeutronPillars`) | None. Its way out is closed (`OpenChannel.proton_held`) | Five of six | Protocol: `g_A` |
| Transfer (`HadronTransfer.VertexStrength`) | Five of six | Five of six | Toll: `g_A` again |

Each of these is given the cited readings and the premises in SCOPE that its module names. **So two numbers are left for the pair: the electric `σ/2` and `g_A`.**

**What `g_A` is.** A d gives its label away at one wall and is a u after it (`E8Action.ConfinedAxialCurrent.vertex_split`). `g_A` says how much of the spin of the nucleon goes with the label. It is no system of its own. **It is one reading that goes through the three systems of the nucleon**, and each gives a factor:

`g_A = 5/3 · (1 + 2 J)/3 · c`

| | A. The room: a quark in the whole | B. The record: spin and label | C. The interface: the pairs around it |
| --- | --- | --- | --- |
| Its factor | `(1 + 2 J)/3`, the spin that a quark keeps. `J` is the join of its two walls | `5/3`, the count | `c`, what the pairs leave |
| Its value | `0.826` in the box, `J = 0.74` | exact | `0.943` |
| Protocol | Two walls are one held record (`E8Transitions.RootHop.wave_held`) | The singlet of colours, so spin and label go together (`HadronAction.HeldNucleon`, `HadronSubstrate.AxialCount`) | A pair is a turn of the hold (premise; `HadronAction.TurnedVacuum`) |
| Map | One wall is read, and the spin with it (`E8Transitions.HeldSpin.kept`) | `5/3` (`AxialCount`) | The slope is read by the spin, with one half (`E8Transitions.WallTurn.half`) |
| Margin | **The join `J` itself. Open, and this decides** | One common wave for all three keeps `5/3`, any other one takes from it (`HadronAction.AxialRoom.deficit`) | A pair costs the mass of a pion at least |
| Toll | The price of a link. It is made by the readers ([E8Action](../E8Action/TODO.md)) | The price of a flip, the gap to the Δ. **No reason.** With no gap `g_A` is `1.322` for `1.298` | One over the decay constant, given the count `1890` |
| Governor | Hops and lines cost the same at rest (`HadronAction.PriceOut.balance`), for a price in proportion | The record turns at one rate | The least state with its pairs. By number |
| Capacity | How far a quark goes: the size of the nucleon | One state of colour | `0.19` pions in the mean. By number |

**So B and C are done but for two prices, and A has one number that nobody has worked out.** It was one entry of six before, and it is a system.

**What `J` is** (`E8Transitions.JoinSlope`). It is what the whole costs more if each quark gets a little more hold of its own. No box and no wave is in this. It is one if a quark stands still, and zero if it only moves.

**By hand, what each `J` gives**, with the cloud done again for each one (`tools/nucleon_cloud_exact.py`):

| `J` | Spin kept | Cloud leaves | `g_A` | Which |
| --- | --- | --- | --- | --- |
| `0.96` | `0.97` | `0.920` | `1.49` | All filled waves, links as long as a nucleon |
| `0.74` | `0.826` | `0.943` | `1.298` | The box, three places on an edge. The scored value |
| `0.715` | `0.81` | `0.945` | `1.276` | What the measured `1.275` asks for |
| `0.70` | `0.80` | `0.947` | `1.262` | About the upper waves of a free quark |
| `0.25` | `0.50` | about `0.97` | about `0.8` | All filled waves, a nucleon that is very many links wide |

* **The pairs can not do it.** At `J = 0.96` they leave `0.92`, and `0.79` is asked for. So of the two ways that were left one is closed.
* **The length of a link alone does not do it either** (`HadronAction.WideJoin`). If a nucleon is very many links wide, `J` is one number for all prices of a line. By number it is `0.19`, or `0.25` with the motion of the middle taken out, so `g_A` is about `0.8`. A pull at short distance does not change this. So long links give far too much, and short ones far too little.
* **Something is missing in the bill**, and it has to give each quark more hold. That bill reads only where the quarks are, so it has no price for a flip either (`WideJoin.no_flip`).
* **The write of the spin is a part of it, and it is not enough.** With one strength it brings `J` to `0.7`, and then the gap to the Δ is three to seven times too small. The strength has to be ten times that of the readers or more. So this is no derivation.
* The rows of the quarks give no `J`. A d for a u costs `5` in a nucleon and `4.57` in the rows, and an s costs `343` for about `164`. These slopes are above one, and a join is not. So a row is not the hold that a quark has in a whole.

**What was overlooked** (zoom out, two things).
1. **What reads a line decides, and not how strong it is** (`HadronAction.EvenSplit`). If what a line costs is hold for the quarks, `J` is `0.71` to `0.83` with nothing put in, and `g_A` is `1.27` to `1.36`. If it is only a price for a place, `J` is `0.19`. And in that bill a quark drags its lines along for nothing.
2. **One keep for all is wrong.** With the measured decays that swap a label, by hand. `k` is what `5/3 · k`, `k`, `−k/3`, `k/3` and `5/3 · k` ask for:

| Decay | Count | Measured | `k` |
| --- | --- | --- | --- |
| n → p | `5/3` | `1.275` | `0.765` |
| Λ → p | `1` | `0.718 ± 0.015` | `0.72` |
| Σ⁻ → n | `−1/3` | `−0.340 ± 0.017` | `1.02` |
| Ξ⁻ → Λ | `1/3` | `0.25 ± 0.05` | `0.75` |
| Ξ⁰ → Σ⁺ | `5/3` | `1.21 ± 0.05` | `0.73` |

No `J` can do this, for `J` is one factor in front of all. So the count of B is not exact in a whole that has a price for a flip. Σ⁻ → n is the test for this: a small count, and with the `k` of the neutron it is off by `5` errors.

**Order.**
1. **The filled waves (`HadronAction.FilledWaves`).** A line gives no hold by itself (`E8Action.LineWeight.no_join`), so all of it comes from here. The pion is a turn of this hold and measures its size. **With the hold and the stiffness of the pion's rows, `J` is `0.51` to `0.59` and `g_A` is `1.07` to `1.15`, with nothing of a nucleon put in.** It does not depend much on the form of the hold, the price of a line or its weight. Two things are open:
   * **Why do the filled waves have so much hold?** A line that acts at once is the wrong bill for this: a pion would be faster than light (`HadronAction.TurnSpeed`). With time and place alike each momentum is too low by one factor, `2.3` to `3.4` ([E8Action TODO](../E8Action/TODO.md), 0). **The numbers for a nucleon in this file still have a line that acts at once**, so `J`, `g_A` and the gap to the Δ have to be found again with the better bill (`E8Action.MirrorTick`). Do not use the numbers for a nucleon here before that.
   * **What is left of `J`, about `0.15`?** The filled waves are taken as they are beside a nucleon. And the gap to the Δ is `60` to `70` MeV for `294`, so a term that sees the spin is still missing. (The gap of the right size that lines with their weight gave before was for quarks with too little hold.)
2. **Relations that ask for no strength.** The labels that a nucleon gives and takes at one wall close on themselves, so the sum over all wholes that it can go to is fixed. For three quarks at rest it is `(5/3)² − 16/9 = 1`: the nucleon less the Δ. Prove this for the whole with its pairs.
3. **The five decays above in one table**, with the count, the join and the pairs of each. One `J` and one price of a flip then have five numbers to meet, and not one.
4. All links by number, on a large lattice. This is a heavy computation and is not done here.

**With the whole cloud `g_A` is `1.298`** against the measured `1.275`, and the lifetime is `853 s`. The cloud can not mend this, and the gap to the Δ is not booked twice in it (`tools/nucleon_cloud_gap.py`). What is left is the join: three places on an edge is the smallest cube, and it is not the fine lattice that light needs ([E8Transitions TODO](../E8Transitions/TODO.md)). So this is again the question of the length of a link.

**`g_A` with no box** (`tools/nucleon_scaling.py`, `tools/nucleon_no_box.py`). The box is a reading. In the total of the nucleon no quark has a box: its spin follows from how it moves, and the price of a link is fixed by the row itself, mass times size `4`. A quark then keeps `0.784`, and with the cloud `g_A` is `1.240`. The box gives `1.298`, and `1.275` is measured. So two shapes that are fixed in other ways lie on both sides, by two or three parts in a hundred. The scored value stays with the box. What the total leaves out: the lower waves of a quark, the exchange of colour, and the price of a flip.

**The same with the price of a link fixed by the link** (HadronAction TODO, `PriceOut`). Rate and inertia of the nucleon have to be one number, and this fixes the price with no row and no radius put in. A quark then spends `0.70` of its bill on its hold and keeps `0.803` of its spin. `g_A` is `1.249`, and the radius `0.774` fm. **This has the upper waves of a free quark alone.** With all filled waves a quark keeps `0.97`, and `g_A` is about `1.5` (HadronAction TODO, `VacuumRoom`). So no number here has a reason yet, and the near ones are no proof.

## Order of work

Ranked by what waits on it, and not by the size of the miss (scoreboard of e8p).

| Order | Item | What waits on it | Can it start now? |
| --- | --- | --- | --- |
| 1 | What a moving part costs the whole (Λ, below) | Λ mass, both kaon masses, the share of s in the moments of Λ and Ω, and the emission count of the kaon (`f_K`, the K/π ratio) | Yes |
| 2 | The emission counts `1890` and `1593` (HadronTransitions TODO) | `f_π`, `f_K`, K/π, π⁰, and the cloud of `g_A` | The pion can. The kaon waits on 1 |
| 3 | `g_A`: what a line weighs, and then the sum over all wholes that a nucleon can go to (`What g_A is`) | The lifetime of the neutron | Yes |
| 4 | The last terms of p and n | One switch for Toll and Margin (`ThreeSystems.counts`). Their masses fit already | No. Waits on the sub-visit operation word (SCOPE) |

The miss of the pion's lifetime is `24` errors of the measurement, but the supplied radiative correction has an error of `0.2 %` of its own, and with it the miss is about `2.3` errors.

## 1. Row terms to derive

Status of every term: OVERVIEW "Row ledger". Work one composite at a time, proton first (its row
matches data to 1e-11, so any change to one of its terms is tested at once). One line per term
that is not derived (D) or a cited reading (C).

### Proton and neutron

Stopped here on the lessons rule (2026-12-21): two runs in a row ended "identify it one level
finer" (`NucleonGross`, `NucleonAllocation`). The common missing object is the sub-visit
operation word (SCOPE). The proton's `−1` is solved since: it was half of a double booking (`chargedReturns`). Covering and reference are cited readings (Row ledger). Open:

- **The neutron's σ/2.** Find what pays it. Data fixes the number (the row matches to 1e-11), and nothing derives it.
  `IsospinSteps` has a rule that holds with an s too: `15.6` and `13.1`. An older lead: a reserve of the clock (`HadronAction.ClockReserve.nucleon`). It needs one bit, the wall at which a refresh starts. It fails for wholes with an s (`not_for_strange`). By hand it gives `10` for `Σ⁻ − Σ⁺` and `5` for `Ξ⁻ − Ξ⁰`, and `15.8` and `13.4` are measured, all in electron masses.
  What it is not:
  * Not work in ticks. The proton and the neutron have the same joint routines over all states (HadronAction `JointRoutine.nucleon_ticks`), and at rest their totals are forced and are mirror images (`RestTotal.nucleon_rest`).
  * Not a move inside the cone (`cone_reallocation`).
  * Not electric. Electric work makes the proton dearer, so it has the wrong sign (`ElectricSplit.proton_pays_more`), and it has the factor `α`. The row leaves room for less than `0.005 α` in the neutron.
  * Not the difference of the d and u rows less the electric work, as far as this can be seen. That difference is `4π − 8 = 4.566`, so the electric part would have to be `2.035`. A charge cloud with the radius of the proton gives `1.56` to `1.81`, by its shape. The sign and the size are right and the number is not. The colour rows are also compared only as ratios (`ReadoutScale`).

  * **Not a hop at all.** There and back the hops of u and of d are one matrix (`HadronAction.ProtonNeutron.hops_alike`). In one total for both nucleons only the walls and the electric field tell them apart. So the neutron costs more by d less u, less the electric part. The row has `σ/2` in the place of this. The two accounts do not agree yet: `4π − 8` asks for an electric part of `2.035`, and three quarks at one place of the silent links give `0.44`.

  **What is found** (HadronAction `OddQuark`). Summed over the five directions, the clock moves `σ/2` with the hops of d and `−σ/2` with those of u. A u and a d can hop together with no step of the clock, and the third quark is left over. So the odd d of the neutron has `σ/2`, and the first d has none.
  **What is open.** The odd u of the proton has `−σ/2`, and its row needs `0`. This is one question now:
  * **Why is the pair of walls read one way?** There and back no price at all tells u from d (`OddQuark.there_and_back`), so what pays has to see the way. Derive this from what the whole reads, or drop the reading.
  * That a step back is no credit is one rule for each hop, and then it is `σ/2` and `0` with no choice of an average (`no_credit`). For both rows no other price fits, if standing still costs nothing (`rows_ask`).
  * That the five directions have the same weight is a premise.
  The line of s (`strangeStep = (σ/2) · G`) is not the same half: the link of s has the sum `σ` (`strange_advance`).
  A lead that is not used: with the half-step, Λ still asks for `4.563 ± 0.012`, and the d and u rows differ by `4π − 8 = 4.566`. It was found with the data in view. Against it: the neutron has a d in place of a u too, and its row has `2.5` and not `4.566`.
- **One switch for Toll and Margin.** The counts `(5, 2)` and `(3, 1)` are one fact, the wires of the boundary with flux (`ThreeSystems.counts`). By hand, of all pairs up to twelve only `(5, 2)` is within three errors of the mass of the proton, and four are for the neutron. What is left: why each wire in use registers one Toll in a refresh, and why the wires with flux share one Margin term.
- **Toll legs and Margin divisors (S).** The cell and particle currencies differ
  (`reflection_exceeds_cell`; `margin_currency_iff`: equal only at provision Δ·j). They stay
  data-selected unless a composite Toll or Margin event is derived.

### Pions

- **Pion upkeep** (HadronAction TODO). Derive the two cells' upkeep, 3.895 per refresh, from the cells' own
  non-Capacity terms. It is not colour work.
- **Content −χσ (C, PM-5 MAP intersection) and one flip per cycle.** Derive the intersection
  credit and the flip workload locally. The flip share is the derived binding coupling.

### Kaons (after the nucleons)

- **The step between the two.** The rule of p and n gives `14.6` electrons from the quarks (`WaysOut.kaon_step`), and with half a unit for the charge `6.2` MeV for the `3.93` that is measured. With the nine returns of a pion it is `2.9`. So the rule is not that of a pair. The quarks give nothing to the step of the pions (`pion_step`), so this one tests the charge alone: do it first.
- **K⁺ offset −9 (O).** Delete it (value change, +9 m_e). Hold until K⁺'s binding and the K⁰ work
  below are derived, so the kaon rows change once.
- **Binding.** `halfTurnShare` is over the 14 type-preserving quark channels; K⁰ = d s̄ is
  type-preserving, K⁺ = u s̄ is not. Derive K⁺'s own binding (HadronAction §2).
- **u→d.** Settled: only the light line changes, one stream at π (`kaon_u_to_d_light_only`).
  Hint: with the returns paid and the binding on K⁰ only, K⁰ − K⁺ needs ≈ 13.5 m_e more K⁰ work.
- **Draft content −σ, Dσ, Dπ, −1/√2 (P)** and the **line cost σ/2·G (P).** Replace with derived
  terms. The re-booking lemmas (`kaon_rebooked_*`) assume the binding is shared; recheck them.

### Λ

- **The price of the strange part.** This is all that is left. The jobs that Λ shares with the neutron are settled (`HadronTemplate.shared_jobs`, `kept_row`). The content of the
  second light d goes, since s carries that cover in its own line (`same_cover`). The proposed half-step `(σ/2)α⁻¹ = 342.590` then misses by `2.33` MeV. The data asks for `347.153 ± 0.012`.
  * **The line of s is a count on the roots.** To go through its eight states and lose none, s needs `172 = DΔ` ticks in all, and a light quark needs `43` (`ParticleAction.QuarkRoutine.strange_least`, `down`, `up`). So the line is there once, `171.030` with the rest of the row (`LightPair.strangeRow_bounds`). The lead `2·DΔ + π` is dropped.
  * **The question is now who owns the other `176.12`.** It is not in the row of s, and it is not one of the neutron's jobs.
  * **Part by part, neutron and Λ differ in one thing**: seven of the eight states of a light part are free to stay, and only four of those of s.
  * Tried: the other parts wait while s is held, and each pays for this. It fails on the kaons. They have one other part and Λ has two, but they ask for more (about three times the row of s beyond it, and Λ once).
  * The parts together (HadronAction `JointRoutine`): light quarks are even and s is odd. So the total of a pion can be zero, and that of a kaon never (`pion_zero`, `kaon_not_zero`). The total of Λ is odd and that of the neutron is even.
  * Next: what a whole pays for a total that can not close, first for the kaon.

## 2. Spin

- **Light flip.** **The three lines of a flip have no reason now**: the colour returns are alternatives of one pair and no lines (`E8Action.PairSubRecord.one_share`). The Δ, the ρ and all rows with a flip rest on this. No value is changed until HadronAction has the price from the hop and the links. The price of a pair is a strength in the total of the nucleon (HadronAction TODO, "The total of a nucleon"). For pairs that share a quark the prices add up (`HadronAction.SpinRate.rate_adds`).
- **Unequal parts.** Derive the reversal duty or partial phase from joint dynamics.
  In the binary model the product requires exactly Δ·rᵢrⱼ reversal ticks per return.
  Identify spectator dependence or additional spin work to break the additive gap tie.
- **Signed baseline.** A pair with spin zero pays nothing, and the signed form is for differences between wholes with the same pairs (`HadronTransfer.SpinFloor.pion`). Write `CompositeTemplate.spin` from that zero, and say what then makes up for the shift that is the same in all rows (`strange_baseline_shift`).
- **Δ.** Derive the charge-dependent Δ boundary terms.
- **Vector versus pseudoscalar.** Derive the difference in non-spin work.

## 3. Constituents across tiers

- Admit s, c and b records on the common hadron clock. Decide whether a multi-line constituent is
  a lower composite. A ParticleConstants support tier ("line") is not one principal-phase line.

## 4. Probes

- **MagneticShare.** Derive the probe operator, inertia and allocation (the μ_Λ core is 7 standard deviations off).

## Uniform-share audit follow-up (2026-12-21)

- **The pion and the kaons.** `CompositeTemplate.proposed` uses `ChannelShares.unitShare` / `halfTurnShare` directly. Neither has a move that goes through the 14 quark channels.
- **The reference.** `Units.inverseD` writes the share `−1/D` as a number. The premise behind it is now only that the step from one direction to the next does not change the allocation (`SingletReference.rows_equal`). Show it for the nucleon.
- **The moments.** For p and n each quark has one third of each reading, proved from the state (`EqualParts.nucleon_share`). Open: that the inertia of a probe is such a reading, and the share of the s in Λ and Ω, which is written as a number.

## The test of a held record

- **The test of a held record.** `PersistenceMechanics.HeldRecord.Held` reads the state and the update alone. In `MesonLines` a record is an argument and is not built. Build it, or say what is missing.

## Borrowed terms to replace

Names are fine. Here a borrowed term did work that PM or E8 has to do. The operation that takes its place is named, and what is left of the borrowed one is in the last column.

| Borrowed | In its place | Left |
| --- | --- | --- |
| The magnetic price of a flip, one over both masses | `E8Transitions.SpinShare`: a hop writes the spin with one over two times the hold (`writes`, `share`), so two records have the product (`pair`) | The size of the price, one line for each return. It is in SCOPE, Pair flip pricing |
| Coefficients of the strong expansion | None yet | **Still published numbers**, in `StrongDressing` and the tau rows that read it |
