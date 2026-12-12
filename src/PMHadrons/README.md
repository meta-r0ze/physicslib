# PMHadrons — composite systems on the E8 substrate

Per-line and per-part constants are in [PMHadronConstants](../PMHadronConstants/OVERVIEW.md).

Lean 4 proofs for the **composite** level of the E8 substrate: elementary carriers persisting
together as a bound many-carrier configuration. It sits between
[`PMElementaryParticles`](../PMElementaryParticles/README.md) (the carriers) and
[`PMAtoms`](../PMAtoms/README.md) (the larger systems built from composites).

```
PMElementaryParticles  →  PMHadrons  →  PMHadronsDecay  →  PMAtoms
 carriers                 composite      their decays        nuclei,
 (protocols, leptons)      systems                           atoms
```

## The frame

Elementary carriers combine into a configuration. A
configuration is a *new persistent system* when it occupies enough substrate cells — each cell
paying the six-pillar budget `α⁻¹` — and it can rearrange by emitting a carrier (a decay). So
the two E8 quantities at this level are:

* the configuration's **occupancy** → its mass (how much substrate the system holds);
* its **overlap with a single outgoing carrier** → its emission amplitude (how readily the
  system sheds a carrier).

The Standard-Model names (proton, neutron, pion, kaon) are **comparison labels**: they say which
E8 composite is being compared with which measured particle, so a derived value can be checked
against data. They are never inputs and never the mechanism. A column headed `0.6σ` is a
comparison, not a derivation.

## Main results

- **Composites assembled from carriers.** `Nucleon` builds the proton/neutron configurations
  from three colour-axis carrier slots — charge and baryon number are sums of substrate
  quantities, not assertions. `Composite` is the one composite type: a list of EP catalogue objects whose
  labels are the sums of the catalogue labels.
- **Composite mass = occupancy cost.** `CompositeMasses` and `MesonMasses`: a composite costs a
  whole number of substrate cells (`n·α⁻¹ + residual`), or the `Δ²`-based nucleon account. The
  values are certified; the rest terms are the paper's proposed ledgers (status `M`), written as
  the six canonical `HadronRest` rows in the OVERVIEW "General form" table and derived one
  composite at a time (TODO). The nucleon's `−πD` is the covering its `ud` pair runs
  (`NucleonBase.residual_is_pair_run`, FC `LightPair`). `Occupancy` formalizes the
  **minimum-room principle** (a persistent placement holds at least `n` cells; below `n` it
  rearranges) and derives the pion's lower bound `≥ χ` from colour neutrality. A meson holds
  `χ + σ·ℓ` cells (Map base + Protocol direction count per line-tier carrier,
  `PMHadronConstants.StrangeCarrier`). A nucleon holds the `Δ²` clock events of the causal cone at unit
  price (`NucleonBase`).
- **Composites as executions: three nested systems and the whole.** The nucleon is a
  `PersistenceMechanics.Execution.CompositeExecution` (`NucleonInterface`). Its ledger terms belong to Paper III's
  three nested rules (Capacity Partitioning: the hold, `ClosedHold`; Reversible Encoding: the
  reference and the covering, `PMHadronConstants.SingletReference`, `NucleonBase`; Impedance Matching: the boundary
  terms) or to the whole's own pillars (Toll, Margin). OVERVIEW, "The composite as three nested
  systems".
- **Decays** (neutron, pion, kaon widths and lifetimes, channels, emission) are in
  [`PMHadronsDecay`](../PMHadronsDecay/README.md).

## Where to look

- **[OVERVIEW.md](OVERVIEW.md)**: what is proved, module by module, the six-pillar occupancy
  account and the composite as three nested systems.
- **[TODO.md](TODO.md)**: open work; §1 (the ledger from the three nested systems) is the main line.

## Build and audit

```sh
./build.sh PMHadrons
```

`AuditDependencies` enforces the layering: PMHadrons is in the Composites group, so no Particles
library may import it, and it may not import `PMHadronsDecay`, `PMAtoms` or `PMCosmology`. Permitted axioms: `propext`,
`Classical.choice`, `Quot.sound`.
