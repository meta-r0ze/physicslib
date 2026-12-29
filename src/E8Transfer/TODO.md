# E8Transfer — open work

## Modules to move here

These are transfer lemmas that E8Action modules still import, so they stay in E8Action for now.
Move each once its E8Action importers no longer need it (or the importer moves too).

| Module | Held in E8Action by |
| --- | --- |
| `KronReduction` | `NodeAmplitude` |
| `NodeAmplitude` (equal-leg value α/2) | `UndetunedWall` |
| `ReferenceNode` | `ReferenceNodeBoundary` |
| `ReferenceNodeBoundary` | `PersistenceSelections` |
| `CarrierAdmittance` | `Machine.ReferenceClassHop` |

## Open

- **Transfer over many nodes.** This library has routes between two nodes and no statement on a chain of them. Transfers in series multiply, so minus their logarithm adds up. `E8Transitions.ShareLaw` calls this the depth, and `E8Constants.Bulk.discrete_attenuation` has the same rule for handoffs. Make it one definition here. It is a depth and not the distance in hops: light that spreads with no loss has no such law.

- Derive the two durations and port boundary conditions for one restoring and one direct operation. Identify the local carrier generator before converting the transfer weight to a rate.

- The amplitude law of each route as a substrate statement (aperture, conductance, series
  admittance), and whether the three modes exhaust the stable transfers (a conjecture in
  `InformationTransfer`).

## Open premises from the E8 audit

Each row is an unforced choice to eliminate (OVERVIEW, "Premise audit").

- **Transfer · node** (SCOPE, Route to carrier rate). `ReferenceRouting` and `NodeElimination` give incidence and a conditional network response. Port drive and carrier coupling are independent.
