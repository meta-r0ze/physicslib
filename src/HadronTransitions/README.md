# HadronTransitions — hadron decays on the E8 substrate

Lean 4 proofs for the decays of the hadron composites (masses in [`HadronConstants`](../HadronConstants/README.md)): the
species decay ledger (`Particle`), channel classes (`ChannelClass`), the
neutron, pion and kaon widths and lifetimes, their channel inventory, emission overlaps and
matrix elements. `PionTransition.pion_muon_chain` joins the charged pion and muon handoffs. Sits above `HadronConstants` (masses) and below [`PMAtoms`](../PMAtoms/README.md);
the lepton decays are in [`ParticleTransitions`](../ParticleTransitions/README.md).

The six inclusive τ rows and the π/K muonic comparisons use supplied inputs listed in
[SCOPE](../../SCOPE.md#outside-comparisons). The Standard-Model names are comparison labels; measured values live only in `tools/e8p`.

- **[OVERVIEW.md](OVERVIEW.md)**: what is proved, module by module, and the E8 decay checks.
- **[TODO.md](TODO.md)**: open work, connecting to the rest of the tower first.

Values: `HadronTransitions.Values` (decay constants, lifetimes, the K/π ratio, the neutron margin).

```sh
./build.sh HadronTransitions
```

`AuditDependencies` enforces the layering: earlier Hadron libraries may not import
`HadronTransitions`, and `HadronTransitions` may not import `HadronTransfer`, `PMAtoms` or `PMCosmology`.
