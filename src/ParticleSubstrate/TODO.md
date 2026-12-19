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

- **Joint spin readout** for `PairSubRecord` (consumer HadronConstants). Common boundary clock
  itself is reduced (SCOPE).

## Lines and interface

- **Independent lines** (SCOPE 45). `LineCount.sector_needs_lines` assumes additive unwrapped phases;
  a product phase fixes a sum only modulo a turn. Needed only for multi-line records (ParticleConstants
  rows above one line).
- **Machine parameters** (SCOPE 66). `Interface` takes a workload, detector and tariff as client
  inputs. Test against set 1 (25 registrations per ordered tick) and the Tier Ladder prices before
  treating them as free.

- **Registration step word (zoom-out 2026-12-19).** Three blocked items reduce to one question:
  which typed steps a record's maintenance runs per refresh. The rule that counts them exists
  (`TickRegistration`), and so does the owner of each operation (`OperationalBilling`).
  Blocked on it: the neutral comparison drive (ParticleConstants, neutrino rows), the composite
  charge-reader cost (HadronConstants §1, `ElectricReader`), and the muon's unbooked registration
  toll (ParticleConstants, muon). Lead to test, not adopted: a charged record re-establishes its
  electric reading on every valid return (`StateIdentity`); under a colour-blind readout the
  returns are the held colour states (E8Action `PairSubRecord`: 1 singlet, 3 q q, 9 q q̄), each a
  distinct landing, so `TickRegistration` counts one event per return per refresh, and one event
  per refresh is one electron unit (`RefreshCost`, `RowRecord.serial_unit_iff`). Checks: electron
  1 (the unit), neutrino 0 (no reader), π⁺ − π⁰ = 9 − (σ−χ)α/χ (4.5934 MeV, data 4.5936). It
  predicts +9 for K⁺ and +3 for p, so their content terms change (`ElectricReader.meson_read_tie`
  then needs the line-part switch). Orbit check (HadronSubstrate `ColourReturns`): colour refresh
  is per payload (E8Constants `GaugeLedgers`), and per-payload exchanges reach all 9 q q̄ states in
  one step; a common exchange would split them 3 + 6. Missing step: a PM rule that a held reading
  registers once per reachable landing (the tau row uses the same quantifier: a held region covers
  every admitted history, `MassHop.third_lifetime_is_refresh`). Open for baryons: per-payload
  exchanges reach all 27 colour triples, while `PairSubRecord` counts antisymmetric pair states
  (3); which count a charged baryon's reading lands on decides the proton's term (27 or 3).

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
  Map + Protocol, Capacity + Margin, Toll + Governor.
  - **Neutral comparison drive.** Identify where the offset is read relative to the
    coupling swap, and whether the local update sends positive incident load
    through a calibrated K leg. Specify the outgoing record and the service that
    pays for it. Coupled wall support and restoring the live reference leave
    this undecided (OVERVIEW, “What repair holds”). Consumer: ParticleConstants Aν and Cν.
