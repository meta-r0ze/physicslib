# PMSubstrate — open work (todo)



## Missing implications

| Intended step | What is needed | Why the current premise is insufficient |
| --- | --- | --- |
| Persistent vacuum -> lattice | Derive an additive discrete address structure and integral quadratic cost from independently specified vacuum constraints | Finite resources or finite descriptions admit many graphs and state spaces; neither forces a lattice or a quadratic cost. |
| Conservation -> theta symmetries | Explain why the vacuum's state enumeration must have the specified T and S transformation laws | Preservation of identity, or even bijective evolution, does not imply modular transformations of a statistical state sum. |
| Persistence -> one time direction | Derive the Lorentzian signature (`DerivedParameters.SignaturePostulate`, `one_time`) from the vacuum's persistence | The signature is a named postulate (PM-1 G); Action and every downstream count (`configDim = (D - q) + 2`) inherit it. |
| Persistence -> minimum rank | Establish the comparison family, cost functional, weights, selection dynamics and why higher ranks are excluded | Survival bias is conditional on hazard and prior assumptions; persistence does not assert global minimization. Even unimodular lattices also exist above rank eight. |
| E8 -> clock/sectors/costs | Derive the physical sector choice, clock interpretation, events, weights, signs, saturation and normalizations | Existence of these objects in E8 does not prove that the vacuum dynamics selects or uses them. |
| Geometric index -> electromagnetic response | Compute the normalized infrared electromagnetic response from that same dynamics; re-derive what `Impedance`'s six terms price (an old pillar reading, may be wrong; the vacuum cell does not use it) | Defining a reciprocal index or assuming the Maxwell matching coefficient does not compute the physical coupling. |

## What the six `Impedance` terms price (cross-cutting)

`alpha^-1 = geometricIndex` is used as a full line plus its upkeep (PMHadrons `MesonLines`:
`alpha^-1 = pi Delta + u`, `u` about `1.947`), by the meson ledgers, and as `alpha`. Each term
already has a reading somewhere in the tower; none is yet derived from one line's pillars at the
physical tick. Term map (2026-12-06):

| Term | Value | Existing reading | Status |
| --- | --- | --- | --- |
| Capacity `pi Delta` | 135.09 | one line's capacity per refresh (KA `LineCount.line_maximum_in_events`, PMAction `ModeRecord.single_line_iff`) | derived |
| Map `chi` | 2 | the two boundary-reference coordinates (FC `BoundaryCredits`, `configDim = (D - q) + 2`); sign `+` here, `-` (credit) in the lepton rows | reading |
| Protocol `-1/(D Delta - sigma)` | -1/167 | one slot's share of the resolution less the embedding | none |
| Governor `-chi/Delta` | -2/43 | per-slot persistence (PMHadrons `TollGovernor`) | reading |
| Toll `chi(D Delta - sigma)/(N^3 sigma D Delta)` | 1.2e-5 | the emission weight (PMHadrons `TollGovernor.emissionWeight`) | reading |
| Margin `1/(L_emb (sigma + 1) Delta^2)` | 2.9e-6 | FC's `margin P` at provision `P = Delta` (`CorrectionsIIMargin.margin_formula`) | shared with FC |

Next: derive each from a line at the physical tick with its references (Map), its slot share
(Protocol, Governor), its emission boundary (Toll) and its refresh (Margin); or show which term is
wrong. This decides `alpha`, the meson masses and the hadron upkeep together.

## Occupancy cost

- Connect admitted configurations to their phase-account footprints and cell ledgers. One event is one radian per refresh; for a record this is now its update phase at the physical tick (`ClockScale.mass_reading_iff`, PMAction `ModeRecord.tick_forced`), so a record's events are its mass. Open: the footprint-to-record bridge for the composite ledgers (Hadrons `Occupancy`, `NucleonBase`: their cell counts as a composite's lines, PMAction `CompositeExecution`). Do not identify classical reversal counts with phase units without a bridge.

## Current priority

Specify the microscopic vacuum state, update, probe and physical operator sectors without
mentioning E8, 43, the six-term expression or the target decimal. Then require each
selection theorem to rule out alternatives within that explicitly stated class.
