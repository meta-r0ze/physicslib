# HadronTransitions — hadron decays on the E8 substrate

Lean 4 proofs for the decays of the composites of [`HadronSubstrate`](../HadronSubstrate/README.md): the
neutron, pion and kaon widths and lifetimes, their channel inventory, emission overlaps and
matrix elements. Sits above `HadronSubstrate` (masses) and below [`PMAtoms`](../PMAtoms/README.md);
the lepton decays are in [`ParticleTransitions`](../ParticleTransitions/README.md).

The Standard-Model names are comparison labels; measured values live only in `tools/e8p`.

- **[OVERVIEW.md](OVERVIEW.md)**: what is proved, module by module, and the E8 decay checks.
- **[TODO.md](TODO.md)**: open work, connecting to the rest of the tower first.

Values: `HadronTransitions.Values` (decay constants, lifetimes, the K/π ratio, the neutron margin).

```sh
./build.sh HadronTransitions
```

`AuditDependencies` enforces the layering: `HadronSubstrate` may not import `HadronTransitions`, and
`HadronTransitions` may not import `PMAtoms` or `PMCosmology`.
