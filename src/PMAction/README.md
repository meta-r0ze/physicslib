# PMAction — Paper II action library

Lean 4 proofs for *Persistence Mechanics of the Quantum Vacuum II: Operational
Action and the Emergent Lagrangian*. This library supplies **shared dynamics,
event accounting and action-response mathematics** to the later papers. In this
repository it builds on `PersistenceMechanics` and `PMSubstrate` and **rejects
imports from Papers III–VI**.

The spectral modules expose Hamiltonians, unitary updates and rest-energy branches.
The [amplitude bridge](OVERVIEW.md#amplitude-walk-and-the-rest-phase-bridge) links the existing lazy classical transfer to expected occupancy cost and a centered phase.
The aligned assembly supplies unitary factors and exact conditional rest matrices. The spacetime Pin action resolves the earlier vector-action commutator obstruction. PMKAutomaton gives the full covariant seed family. Physical seeds, factor-order covariance, sectors and the energy reference remain open (see OVERVIEW). For accounting,
use `EventAccounting.eventWeight` and `TollAmplitude.weightedFlagCost`.
The diagonal schedule uses the same sum.

## Main result

`PMAction.Main.hermitian_action_response` (`PMAction/MainTheorem.lean`) packages a
constructed response model. For a supplied finite Hermitian generator `H` and
normalized complex amplitude `φ`, its transport is unitary and its two-branch
response is

    (1 − Re⟨φ,Uφ⟩)/2 = ‖φ − Uφ‖²/4,

with the squared displacement equal to `t²‖Hφ‖²` up to an explicitly bounded
fourth-order remainder. These results do **not** select a physical generator, gauge
representation, state/readout contract or primitive implementation.

Shared results also include the **conservation → continuity** derivation
(`Continuity`) and the **gravitational weak-field reconstruction** from the
capacity ledger (`WeakField`, with `ν = PMSubstrate.E8Values.nu = 16`): `g_00 = −(1+2Φ)` for
both the paper's linearized pair and the exact clock-squared pair, with
`Φ = −K/ν + K²/(2ν²)`. The **discrete causal structure** (`DiscreteCausal`) and the
**discrete response law** (`ResponseLaw`: Laplacian source-neutrality) and the
**Coulomb kernel** interface (`CoulombKernel`: `lap G = δ`, concrete 2/3/4-site
path Green functions) are derived from
the actual update stencil and adjacency, not postulated.

## Where to look

- [PMKAutomaton.Machine](../PMKAutomaton/OVERVIEW.md#node-registration-records-and-decay) contains the native
  operations that build with PMAction.

- **[OVERVIEW.md](OVERVIEW.md)** — what is proved and reusable: the module map,
  the spectrum/split/locality results, the interpretation boundaries, and what each
  later paper may rely on. **Start here to find a theorem you can use.**
- **[TODO.md](TODO.md)** — the remaining obligations, one
  list, with nothing already done.

## Build and audit

Lean 4.34.1; the whole tree is one Lake package (see `AGENTS.md`), then run:

```sh
source ~/.elan/env
./build.sh PMAction
```

`LAKE_BIN` can name a specific Lake executable. `./build.sh PMAction` builds the
default library; whole-tree axiom/import audits run with `./build.sh audit`.
The library rejects Paper III–VI imports. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted. A successful audit certifies the statements under their
stated hypotheses; it does **not** select the physical inputs.

## Verification

Run `./build.sh PMAction` and `./build.sh audit`. No Paper III–VI imports; permitted axioms `propext`, `Classical.choice`, `Quot.sound`.

Generation ownership and upstream/downstream failure lookup are in the
[Generation chain](OVERVIEW.md#generation-chain) table.
