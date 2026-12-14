# E8Substrate — Paper I substrate

Lean 4 proofs for *Persistence Mechanics of the Quantum Vacuum I: The E8 Substrate and the
Fine-Structure Constant*.

- What is checked: [OVERVIEW.md](OVERVIEW.md) — main theorem, postulates, six terms, module map.
- What remains: [TODO.md](TODO.md) — the missing physical implications.

Build: Lean 4.34.1, in the single Lake package of this repository, with the
vendored `classification/` package.

```sh
lake exe cache get
./build.sh E8Substrate
```

`./build.sh E8Substrate` builds the library. The whole-tree audits run with
`./build.sh audit` (strict axioms, readable/import checks, class-number audit).

- **E8Margin.** Substrate phase margin `(Δ−χ)/Δ = 41/43` and its application to channel weights.

- **Event probability and Toll.** `PersistenceMechanics.EventCount` defines
  uniform event probability and expected cost. NetCost keeps the vacuum ledger. Use the Toll boundary names
  for the sample and `tollTerm` for the price.
- **Units.** SIUnits derives the real conversion factors from exact rational
  inputs. Electron time stays in the ParticleAction lifetime conversion.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.
