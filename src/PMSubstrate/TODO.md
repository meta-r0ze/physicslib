# PMSubstrate — open work (todo)



## Missing implications

| Intended step | What is needed | Why the current premise is insufficient |
| --- | --- | --- |
| Persistent vacuum -> lattice | Derive an additive discrete address structure and integral quadratic cost from independently specified vacuum constraints | Finite resources or finite descriptions admit many graphs and state spaces; neither forces a lattice or a quadratic cost. |
| Conservation -> theta symmetries | Explain why the vacuum's state enumeration must have the specified T and S transformation laws | Preservation of identity, or even bijective evolution, does not imply modular transformations of a statistical state sum. |
| Persistence -> one time direction | Derive the Lorentzian signature (`DerivedParameters.SignaturePostulate`, `one_time`) from the vacuum's persistence | The signature is a named postulate (PM-1 G); Action and every downstream count (`configDim = (D - q) + 2`) inherit it. |
| Persistence -> minimum rank | Establish the comparison family, cost functional, weights, selection dynamics and why higher ranks are excluded | Survival bias is conditional on hazard and prior assumptions; persistence does not assert global minimization. Even unimodular lattices also exist above rank eight. |
| E8 -> clock/sectors/costs | Derive the physical sector choice, clock interpretation, events, weights, signs, saturation and normalizations | Existence of these objects in E8 does not prove that the vacuum dynamics selects or uses them. |
| Geometric index -> electromagnetic response | Compute the normalized infrared electromagnetic response from that same dynamics; the six terms price a minimal defect (OVERVIEW, "Six terms"); `alpha = 1/Z_geo` is its admittance per cycle | Defining a reciprocal index or assuming the Maxwell matching coefficient does not compute the physical coupling. |

## The six terms and the Execution layer

The six terms are derived (OVERVIEW, "Six terms": `NetIndex`, `PersistenceEvents`,
`CapacityBarbier`, `Descartes`, `TollFilters`, `PersistenceMaximin`, `MainTheorem`) as the expected
transitions per cycle of a minimal defect, under the postulates and PM-1's stated readings. Open:
the same defect as a record of PMAction `Execution/` (comparison in PMAction OVERVIEW, "Necessity
and price"): Capacity agrees exactly (PMAction `DefectPrice.capacity_two_ways`). Toll and Protocol: the record gives
the price `c₀` and presence, System 2 the frequencies (`DefectPrice.toll_price_pos_iff`). Open: those
frequencies computed from a record acting on vertex configurations (PMAction TODO, bridge (b)).

## Occupancy cost

- Connect admitted configurations to their phase-account footprints and cell ledgers. One event is one radian per refresh; for a record this is now its update phase at the physical tick (`ClockScale.mass_reading_iff`, PMAction `ModeRecord.tick_forced`), so a record's events are its mass. Open: the footprint-to-record bridge for the composite ledgers (Hadrons `Occupancy`, `NucleonBase`: their cell counts as a composite's lines, PMAction `CompositeExecution`). Do not identify classical reversal counts with phase units without a bridge.

## Current priority

Specify the microscopic vacuum state, update, probe and physical operator sectors without
mentioning E8, 43, the six-term expression or the target decimal. Then require each
selection theorem to rule out alternatives within that explicitly stated class.
