# HadronAction — the composite's own execution

The second hadron library: what a composite does, read from its parts. `HadronForm` reads the
closure, charge, signed down-type content, unsigned light d slots (`LightContent`), line parts and cover returns. `ElectricReader` relates charge to signed content and separates shell flux from demand. HadronConstants prices the structural switches in
`CompositeTemplate.row`. `ClosedHold` gives
the closed hold's tier-indexed regulation. `NucleonInterface` writes the nucleon as a
`PersistenceMechanics.Execution.CompositeExecution`: parts, binding, interface and whole.
`slotNucleon` uses one set of light parameters per quark type for both nucleons.
`NucleonInventory` classifies a refresh of mode and cover steps with local owners. `InterfaceBilling` prices the interface lines under bounded debt and derives their minimum count.
`NucleonOperations` tests unit and covering credits against local work, realizes stationary line phases and distinguishes clock, site and port registration.
`NucleonAllocation` checks electric and boundary work against the occupied cone on the same clock.
`NucleonGross` assembles the calibrated stationary refresh, with one update per occurrence and a separate test of cone timing.
`EventPassages` counts the records an event on a coloured constituent moves.

`slotNucleon` induces its whole from the three clocks. `slot_linked` proves the link and
`slot_pillars` gives the six necessities with the calibrated rest reading. Masses that read this execution are in [HadronConstants](../HadronConstants/README.md).

[OVERVIEW](OVERVIEW.md) maps the declarations and their scope. [TODO](TODO.md) lists open work.

Imports: HadronSubstrate and everything earlier. It must not import HadronConstants or a later
library (`src/AuditDependencies.lean`). Allowed axioms: propext, Classical.choice, Quot.sound.
