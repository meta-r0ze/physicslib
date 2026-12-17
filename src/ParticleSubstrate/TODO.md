# ParticleSubstrate — open work

Checked mathematics is in [OVERVIEW](OVERVIEW.md); named physical admissions are in
[SCOPE](../../SCOPE.md#named-premises). Mass rows are owned by ParticleConstants.

**Status.** The automaton's six pillars are closed: set 1 (architecture) in `AutomatonRequirements`
and `TollBooking`, set 2 (the unit record on the exact serial tick) in `RefreshCost`, priced by
ParticleConstants `RowTemplate.row_e` (`RowRecord.serial_unit_iff`). What remains below are named
premises of records that run on the automaton, not open pillars of the automaton.

[Reference record](OVERVIEW.md#reference-record) is closed, on the torus (viable within `W ≤ R` after the first orbit, `RecordSupply.run_preserves`) and on the open lattice (exact).

## Colour record

- **Colour disturbance contract.** Identify a recurring internal colour action and its viability gap.
  The walk's √2 rate ratio is excluded (`ColourMap.spectator_excludes_drift`).
  Zoom-out (2026-12-17): the contract as posed asks for an irrational turn, and E8 events cannot
  supply one. A colour event is a colour root reflection (E8Action `RootMaintenance.event_is_root`,
  `FactorRepair`), so colour's own events generate only colour permutations, a finite group, and
  the abelian phase that rides on events is a scalar, which does not move relative colour. The step
  diag(u, 1, ū) of `colour_step` is a scalar times a permutation only when u = 1
  (`ColourMap.colour_step_not_permutation`). Proposed
  reframing: drop the irrational step. Take the colour Weyl cycle (order 3) as the recurring action;
  `UncorrectedWander` then needs only one orbit point outside the viable set, not an irrational
  orbit. Open: that viability gap.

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
