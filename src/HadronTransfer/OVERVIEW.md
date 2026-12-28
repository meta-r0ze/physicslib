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

Put in: the size `f`, the pion as a free wave with `v² = f²/2ω`, and nucleons that do not move. The spins are not in it.

## What is elsewhere

| Topic | Where it is | Note |
|---|---|---|
| Nucleus as a composite of nucleons | PMAtoms `NucleusInterface`, `LinkWeights`, `TwoLedger` | Atom-level reading of the nucleus; it stays in PMAtoms |
| The nucleon's pion cloud (`g_A`) | HadronTransitions `PionCloud` | NeutronContinuum reads it, so it cannot move up here |
