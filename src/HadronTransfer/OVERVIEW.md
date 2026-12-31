# HadronTransfer — overview

This library is for transfer *between* hadrons: a record that leaves one hadron and
enters another. One hadron becoming its products is a transition (HadronTransitions). A composite's
own parts and binding are its action (HadronAction).

## Two nucleons (`NucleonExchange`)

| Question | Answer | Where |
| --- | --- | --- |
| What can cross? | Only what has no colour, if both nucleons keep none. So one quark can not cross | `crosses_colourless`, `quark_stays` |
| What makes a proton a neutron? | The two differ in one slot: u in the place of d. A u and an anti-d of one colour leave the proton. They have the labels of `π⁺` | `one_slot`, `charge_crosses` |
| Can it leave for good? | No. A neutron and a `π⁺` cost more than a proton. So the state between is off its bill | `not_open` |
| With what amplitude? | Two steps of one unit, in two orders: `−2 v² ω/(ω² − δ²)`. `ω` is the bill of the pion and `δ` that by which the neutron costs more | `crossing` |
| How far? | The coupling is `−f²/(k² + M² − δ²)`, so it falls off over `1/√(M² − δ²)`, about the length of the pion | `as_range`, `range_real` |

**The six pillars of this transfer** are in `VertexStrength`. Five are there. The Toll, the strength of one step, is no number of its own: it is `g_A` over the decay constant of the pion (`strength`), and its square over `4π` is `0.0752` to `0.0755` with the values of E8 (`strength_is`, proved given that the pion takes hold of the axial current).

Put in: the size `f`, the pion as a free wave with `v² = f²/2ω`, and nucleons that do not move.

## Spin and pion labels (`PionSpin`)

`states` checks both spins of p and n against `AxialCount`. Projecting the sum over the three quarks gives 5/3 times the nucleon operator for all nine components (`nine`). With a bare quark coupling this gives 25/9 for two vertices. A nucleon coupling already includes the projection.

Assume a step proportional to (σ·k)τ. For a unit direction with component z along the spin axis, `directions` and `central` give these diagonal factors. The charged column sums X and Y, the neutral column uses Z.

| Spin and pn label | Spin factor | Charged average | Neutral average | Sum |
|---|---|---|---|---|
| ↑↑, odd | z² | −2/3 | −1/3 | −1 |
| Symmetric middle triplet, odd | 1−2z² | −2/3 | −1/3 | −1 |
| Antisymmetric singlet, even | −1 | −2 | +1 | −1 |

An isotropic second moment gives the axial average since the factors are quadratic. The two charged time orders in `crossing` give the full pn swap amplitude 2c. Both neutral orders have gap −ω₀ (`orders`). With radial weights c and h per component, the averages are (−2c−h)/3 and −2c+h. They agree exactly when c = h (`split_iff`). The directional part survives before averaging. Its effect on binding needs a nuclear wave.

## Two nucleons at one place (`OnePlace`, `OverlapSlots`)

| Question | Answer | Where |
| --- | --- | --- |
| Do the labels of the catalogue say if two nucleons meet in a slot? | No. They fix one order of the colours, and each order is in the singlet | `OverlapSlots.fixed`, `rival` |
| What does a register hold of one nucleon? | What is at each colour. The part numbers are not needed | `HadronSubstrate.ColourNames` |
| Which joint states are there, if spin is part of the slot? | `56`, for all pairs. **Nothing is shut out, and what keeps nucleons apart has to be a price** | `OnePlace.spin_in_slot` |
| And if the spin is what a slot holds? | `20`, for a proton with a neutron. **Two protons do not fit at one place, and two neutrons do not** | `OnePlace.spin_in_content`, `no_two_alike`, `mixed_fits` |
| Which of the two is it? | The first, if each carrier hops by itself (SCOPE, "Exchange of two carriers"). The second then leaves no state of two carriers. This takes all three directions of space | `OnePlace.content_needs_whole`, `two_directions` |
| How much of two nucleons is in it? | `1/9`, for spins alike and for spin zero. Nothing for two alike nucleons with spins alike (proved, given that each carrier hops by itself) | `SlotOverlap.overlap`, `forbidden` |
| How many colourless states are there? | `50`. The two that hold a part of two nucleons occur once each (by number) | `tools/six_quarks.py` |
| Is it two nucleons, or one record of six quarks? | **One record.** No place and no label says which three is a nucleon, and any three are colourless with the weight `1/5`. Apart, the place says it (proved, given that a record with colour does not persist) | `OneWhole.share`, `by_place` |
| What does the spin exchange cost beyond two nucleons apart? | `63/2` lines for spins alike and `51/2` for spin zero (proved given "Pair flip pricing" for each of the 15 pairs) | `Contact.returns`, `bills` |
| Do two nucleons keep apart? | **Yes, in both channels, whoever pays the exchange.** If it is in the row of each nucleon, the six cost more than the two rows, with `7` lines to spare for credits. If it is on top, they cost more even if the row of a neutron is saved (proved given the price of a flip, and that the pairs add up) | `SpinFloor.included`, `additional`; `OneWhole.repels` |
| Do pairs that share a quark add up? | Yes, if the exchange of a pair is a term of the total of the pulse. The state of the six is an own state of each of the sums (by number) | `HadronAction.SpinRate.rate_adds`, `tools/six_quarks.py` |
| Which zero of the spin price is right? | A pair with spin zero pays nothing. The signed form gives the pion a price below zero, so it is only for differences between wholes with the same pairs | `SpinFloor.pion`, `Contact.offset` |
| What is the cover of the one record? | It closes, one u quark has no rest slot, and the cover has two returns in place of four | `JointCover.merged`, `apart` |

## What is elsewhere

| Topic | Where it is | Note |
|---|---|---|
| Nucleus as a composite of nucleons | PMAtoms `NucleusInterface`, `LinkWeights`, `TwoLedger` | Atom-level reading of the nucleus; it stays in PMAtoms |
| The nucleon's pion cloud (`g_A`) | HadronTransitions `PionCloud` | NeutronContinuum reads it, so it cannot move up here |
