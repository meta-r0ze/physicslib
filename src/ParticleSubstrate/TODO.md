# ParticleSubstrate — open work

Checked mathematics is in [OVERVIEW](OVERVIEW.md); named physical admissions are in
[SCOPE](../../SCOPE.md#named-premises). Mass rows are owned by ParticleConstants.

**Status.** The automaton's six pillars are closed: set 1 (architecture) in `AutomatonRequirements`
and `TollBooking`, set 2 (the unit record on the exact serial tick) in `RefreshCost`, priced by
ParticleConstants `RowTemplate.row_e` (`RowRecord.serial_unit_iff`). What remains below are named
premises of records that run on the automaton, not open pillars of the automaton.

[Reference record](OVERVIEW.md#reference-record) is closed, on the torus (viable within `W ≤ R` after the first orbit, `RecordSupply.run_preserves`) and on the open lattice (exact).

## Colour record

- **Colour disturbance contract.** Reduced; one reading to audit (SCOPE, Colour disturbance contract).
  No irrational colour turn exists on E8 events (`ColourMap.colour_step_not_permutation`), so the
  disturbance is a colour exchange: a finite-order permutation. A finite orbit needs only one
  non-viable reached state (`UncorrectedWander.leaves_viable_not_persists`). For a record whose
  identity reads its colour, the exchanged label is that state, and every coloured carrier is moved
  by some exchange (E8Constants `CarrierActions.colour_exists_iff`, `support_counts`: 12).
  Audit: colour refresh events recur on coloured payload every phase (`GaugeLedgers`, colour
  requirement), and on an isolated record they act as uncorrected exchanges, because the vacuum
  holds no colour reference to restore against (`ColourMap.vacuum_reference_not_persistent`).

## Stream binding

- **Common boundary clock.** Shared physical occupation and refresh parity without extra service.
  Establish the joint spin readout required by `PairSubRecord`.

## Lines and interface

- **Independent lines** (SCOPE 45). `LineCount.sector_needs_lines` assumes additive unwrapped phases;
  a product phase fixes a sum only modulo a turn. Needed only for multi-line records (ParticleConstants
  rows above one line).
- **Machine parameters** (SCOPE 66). `Interface` takes a workload, detector and tariff as client
  inputs. Test against set 1 (25 registrations per ordered tick) and the Tier Ladder prices before
  treating them as free.

## Named premises (not worked unless a value needs them)

The node's laws hold for every admitted update; its implementation is not open work
(ParticleAction OVERVIEW, "Lessons from the node and flavour work").

- Cycle transport and holonomy from the joint reference-sector update and a physical readout
  or lift. Endpoint carrier angles, a stream spectral gap and slot elapsed time do not select the
  node event's operator, occupied eigenmode or phase. A projected shorter cycle needs its own
  successor and clock map.
- Catalogue-mode/readout identification, companion updates and physical label-state admission
  for downstream charged-current transitions. Flavor consumes these maps; ParticleSubstrate must
  not import Flavor or later libraries to select them.

- **Transmission subsystem.** Define transmission as a persistent system of its own, beside HandoffAdmittance,
  OpenHandoff and TwoSiteHandoff, with
  six pillars: Capacity (ports, carrier addresses), Map (which distinction goes to which
  record), Protocol (exchange versus through-flow, `HandoffAdmittance.through_eq_conductance`,
  E8Transfer NodeElimination), Governor (unitary, no duplication), Toll (the compulsory event sequence),
  Margin (repeatable delivery, `OpenHandoff.acceptance_iff_supply`). Solve in pairs:
  Map + Protocol, Capacity + Margin, Toll + Governor. First question: is a comparison
  transport (a record read against the reference) the same execution as a generation
  transfer? ParticleAction `NodeBoundary` classifies generation transfers only. Also test whether a
  class-2 (promotion) incidence is a capacity expansion (`InformationTransfer.promotion_expands`)
  and not a handoff. Consumer: ParticleConstants neutral records (Aν and Cν).
  Zoom-out 2026-12-18. The library already prices a node crossing in two ways.
  Transfer (mixing): one leg is a probability α, two legs an amplitude α
  (E8Transfer `NodeElimination.one_leg`, `two_legs`). Maintenance (a mass row): each leg adds
  the reflected-load series a/(1−a), a = α (ParticleConstants `MassInterface.per_leg_series`,
  `RowTemplate.row` Toll legs). A neutral comparison corrects the record every refresh and is
  priced by `SectorMargin.refreshCost` (`linear_assembly`), so it is maintenance. Reading: the
  silent read route crosses legs 0 (U, class 0) then 1 (K, class 2), so ν₃ pays one Toll leg in
  Cν, and A stays 0, 1, 2. Steps to audit: (i) the read is maintenance, not transfer; (ii)
  `RowTemplate.row` pays Toll legs only at tier ≥ 1 (the electron lists legs but pays none), so
  state why that gate does or does not apply to a neutral read. Hint check only: the transfer
  reading gives m₃/m₂ ≈ 6α ≈ 0.04; the maintenance reading gives 6 to 6.04 (hint 5.82 ± 0.09).
