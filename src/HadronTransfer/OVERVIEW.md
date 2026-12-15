# HadronTransfer — scope

No module yet. This library is for transfer *between* hadrons: a record that leaves one hadron and
enters another. One hadron becoming its products is a transition (HadronTransitions). A composite's
own parts and binding are its action (HadronAction).

| Topic | Where it is now | Note |
|---|---|---|
| Nucleon–nucleon transfer (pion exchange) | not in Lean | First item; it is the input for PMAtoms N1 |
| Nucleus as a composite of nucleons | PMAtoms `NucleusInterface`, `LinkWeights`, `TwoLedger` | Atom-level reading of the nucleus; it stays in PMAtoms |
| The nucleon's pion cloud (`g_A`) | HadronTransitions `PionCloud` | NeutronContinuum reads it, so it cannot move up here |
