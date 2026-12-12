# PMHadronConstants — per-line and per-part hadron constants

Lean 4 proofs for the hadron constants defined before any composite. The library holds
coefficients; [`PMHadrons`](../PMHadrons/README.md) holds composites, ledgers and share readings.

| Start here | Purpose |
| --- | --- |
| [OVERVIEW](OVERVIEW.md) | Module-by-module checked results |
| [TODO](TODO.md) | Stage 2 moves of modules that still read composites |

Modules: `Units`, `AxialCount`, `ChannelShares`, `SingletReference`, `TollGovernor`,
`StrangeCarrier`, `SpinFlavor`, `StrongDressing`.

Layer rule: this library reads the substrate, the Pillar rules and the carrier libraries. It does
not import `PMHadrons`, `PMHadronsDecay`, `PMAtoms` or `PMCosmology`.
