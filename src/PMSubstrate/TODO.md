# PMSubstrate — open work (todo)

1. Derive the muon terms one at a time from executions with named baselines: independent occupied phase lines, actual spin/Protocol savings, physical sharing/removal for the Map anchor, and distinct leak/return events. A compatible sign is not a mechanism.
2. Test whether the measured muon residual is one Toll event by deriving its execution and price; the tools/diagnostics comparison is a target, not a premise.
3. Derive tau, then quark terms with the same grammar. Supply actual additive shared sets/cells before using inclusion-exclusion or Euler counts.

- Derive the occupied footprint-to-phase identification and the physical unit calibration in [SCOPE](../../SCOPE.md#named-premises). The first-order charged Economy phase is zero; derive the next-order phase before using it as the electron unit. Keep the exact full-wall and effective singular operators distinct until their bridge is proved.

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises).

Checked mathematics is in [`OVERVIEW.md`](OVERVIEW.md). This file lists what is still
missing. The main theorem is conditional on the postulates in `OVERVIEW.md`; the open
items are the arrows from persistence to those postulates and from the substrate to the
measured coupling.

## Missing implications

| Intended step | What is needed | Why the current premise is insufficient |
| --- | --- | --- |
| Persistent vacuum -> lattice | Derive an additive discrete address structure and integral quadratic cost from independently specified vacuum constraints | Finite resources or finite descriptions admit many graphs and state spaces; neither forces a lattice or a quadratic cost. |
| Conservation -> theta symmetries | Explain why the vacuum's state enumeration must have the specified T and S transformation laws | Preservation of identity, or even bijective evolution, does not imply modular transformations of a statistical state sum. |
| Persistence -> minimum rank | Establish the comparison family, cost functional, weights, selection dynamics and why higher ranks are excluded | Survival bias is conditional on hazard and prior assumptions; persistence does not assert global minimization. Even unimodular lattices also exist above rank eight. |
| E8 -> clock/sectors/costs | Derive the physical sector choice, clock interpretation, events, weights, signs, saturation and normalizations | Existence of these objects in E8 does not prove that the vacuum dynamics selects or uses them. |
| Geometric index -> electromagnetic response | Compute the normalized infrared electromagnetic response from that same dynamics | Defining a reciprocal index or assuming the Maxwell matching coefficient does not compute the physical coupling. |

## Occupancy cost

- Connect admitted configurations to their phase-account footprints and cell ledgers. One event is defined as one radian per refresh; the physical realization of the full cell price remains open ([SCOPE](../../SCOPE.md#named-premises)). Do not identify classical reversal counts with phase units without a bridge.

## Current priority

Specify the microscopic vacuum state, update, probe and physical operator sectors without
mentioning E8, 43, the six-term expression or the target decimal. Then require each
selection theorem to rule out alternatives within that explicitly stated class.

The alternative routes and necessity tests are in `PMSubstrate/Research/`.

## Downstream constants to repoint

- Repoint `PMFlavor.CKM.αinv` to `geometricIndex`. Keep the separate cell-price reading and its equality.
- Repoint the PMAtoms.Invariants.Δ alias to E8Values.Delta.
  Use it for the receiver clock size when the type expresses the baseline ring.

## Physical clock calibration

- Derive or externally calibrate the physical root-update duration; Delta fixes a count, not kappa (`ClockScale.TickDuration`; [SCOPE](../../SCOPE.md#named-premises)).

## Six-pillar necessity: execution bridges still open

Instantiate `PersistenceMechanics.PillarNecessity.Model` from the system's own
execution and prove its scoped `Persists` before using `six_necessary`. The
audit found no complete instance in the modules below. These are missing
mechanisms to derive, not additional premises or changes to numerical values.

| System | Existing object | Open mechanism |
| --- | --- | --- |
| `Impedance` | `impedance`: signed sum of six scalar terms. | Capacity: no reserve/intake/demand trajectory. Margin, corrected-record Map, exchanging Protocol, duration-floor Toll and feedback Governor are not supplied by the scalar sum. Unit weights remain a model definition. |
| `RequirementMap` | `geometric_reading`: finite cost levels and bijective update; `consequence_holds`: substrate consequences. | Map: no record with positive drift and reference repair. Margin: no robust viable boundary. The requirements instance is not the combined six-mechanism lifetime model; resource, replica, duration-floor and feedback dynamics remain to be identified. |
