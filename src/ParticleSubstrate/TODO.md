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

- **Joint spin readout.** HadronAction `NucleonSpin` reads the joint spin on the three carriers. What the
  binding does to it (aligned reversal) is owned by the HadronAction TODO.

## Lines and interface

- **Independent lines** (SCOPE, Coherent phase and workload). `LineCount.sector_needs_lines` assumes additive unwrapped phases. Extend the single-record billing to justified multi-line owners;
  a product phase fixes a sum only modulo a turn. Needed only for multi-line records (ParticleConstants
  rows above one line).
- **Machine parameters** (SCOPE, Execution workload). `Interface` takes a workload, detector and tariff as client
  inputs. Test against set 1 (25 registrations per ordered tick) and the Tier Ladder prices before
  treating them as free.
- **Intertwining theorem.** Relate the native single-edge hop and packet/class operators to a chosen 16-slot wire update (`Components`).

- **Channel-service ownership (restated 2026-12-19).** Two layers must not be mixed.
  (i) The D4 channel layer: the refresh has 43 slots, 32 channel services and 11 idle slots
  (`SubstrateSchedule.refresh_counts`); the reference books the two lepton-axis signs per sector
  (4 services, `VectorChart.least_hop_support`), leaving 28 = 2·(6+8) (`VectorChart.residual`);
  the idle slots host no service. (ii) The record layer: a record's operations run on its own
  43-tick clock as an `OperationalBilling.Cycle` (the electron's 43 visits, `serial_priced_unit`;
  composite lines, `InterfaceBilling.interfaceLinesFor`), and tick placement enters no price
  (`Cycle.retiming_total`). No hadron or lepton row reads layer (i). Open, as a feasibility
  question only: which record owns each of the 28 residual channel services, and whether every
  record's operations fit in them. HadronAction's open services are layer-(ii) operations and do
  not wait on this.
- **Registration step word (zoom-out 2026-12-19).** Three blocked items reduce to one question:
  which typed steps a record's maintenance runs per refresh. The rule that counts them exists
  (`TickRegistration`), and so does the owner of each operation (`OperationalBilling`).
  Blocked on it: the neutral comparison drive (ParticleConstants, neutrino rows), the composite
  charge-reader cost (HadronConstants §1, `ElectricReader`), and the muon's unbooked registration
  toll (ParticleConstants, muon). For charged records the count is already a cited reading:
  state identity (`StateIdentity.validReturns`) with "a held reading is paid once per valid
  return" (ParticleConstants `MassHop.held_return_counts`, the rule behind tau's χ, b's σ, c's 1).
  The electric reading is colour-blind, so every held colour state is a valid return
  (E8Action `PairSubRecord.held_on_all_colours`: 1 singlet, 9 q q̄). Per-payload colour refresh
  reaches them all (HadronSubstrate `ColourReturns`). See HadronConstants TODO §1 for the
  consequences (π derived in Lean, `CompositeTemplate.pion_charged_returns`; baryon count 1,
  `PairSubRecord.baryon_held_on_one`). The neutral drive and the muon toll stay open: a neutral
  record holds no electric reading, so it has nothing to pay per return.

## The motion of a record

- **One pass of the walk.** With one hop for each tick, a pass at each tick is excluded (`PassReach`). A refresh has at most three passes, and one if each factor is registered. Open: which count, and what argument each pass has. The readings
  that use 43 passes (`RefreshCost`, `ReservedRecord`, ParticleConstants `RowRecord` and `ElectronBilling`) stay until then.
- **Which walk is the electron's.** `ForwardStep` is a unitary one-hop step with no order and no Wilson term. The certified rows read the Wilson walk. Four premises are left:
  1. the fermion's tick is one of the six forward spacetime roots. Of the 22 forward roots, one more keeps the place (`E8Transitions.RestTicks.stillTick`), and eight go half a hop on each axis with another key. What rules them out for a fermion?
  2. the bridge between a sector and its mirror. Two candidates are closed. The wall hop takes one half of the states (`StayStep.wall_hop_half`). The tick that stays moves the internal address and does not come back (`only_hops_return`, `addressed_iff`). What is left: an exchange on
     the place, at the same tick as the hop, that moves no address (`ForwardStep.pair`). Find it in the carrier or reference operations. Or show that the internal address is not kept, by a reference that restores it;
  3. its angle `μ`. One radian for each refresh would be `μ = 1/43` for each tick. That is a reading and not a derivation;
  4. the speed: `1/√3` of a hop for each tick. `FixedWalk` asks for `1`. Light must have the same speed (E8Action TODO, **Speed of light and of the fermion**).
  Then compare the gap, the light and heavy clock and the generation index. Stop before a value changes.
- **The twelve silent roots alone.** On E8 forward and backward hops give matter a fourth direction (`E8Transitions.OwnCount`), and `WilsonRoots` has them. 74 declarations use `FixedWalk.fixedRates`, directly or through others, in 15 files here and 5 in ParticleConstants. None of them reaches e8p.
  * **With no coin they are not the electron** (`SilentElectron`). At the price `√2/12` the wave at rest has the bill `1` (`rest_unit`), but a wave at the momentum `π/2` along each axis costs nothing, at each price (`zero_wave`). The vacuum would fill with free pairs.
  * **They need the coin `2√2`.** It has the same bill at rest (`mirror_unit`), and the wave at rest is the lowest near it (`mirror_rises`). Derive it, or a coin that depends on the momentum. Twice the sum of the twelve is a hint: it is the same walk with the other sign of the sum.
  * The speed is `2/3` at this price and not `1`, and matter is not round to the next order (`tools/which_hop.py`).
- **Units of the electron's walk.** `HopsPerUpdate` has it as one number `ρ`, the hops of light in an update. What fixes it is open. Do not take it from what is measured. `ElectronAudit`: the coin `1` reads the lattice step as one electron unit, and `ClockAxis` with `recordTick` reads it as `1/43`. Derive the step of the lattice in
  electron units. No value depends on it: the row `1` comes from `RowTemplate.row_e`, and `RowRecord.serial_unit_iff` fixes only the phase for each tick. On the ordered tick
  (`tools/serial_curvature.py`) the negative coefficient stays, and at the gap `1/43` with a tick of one hop the rest level is `0.318`. The coins found there with the phase `1/43` have `c²` below `0.2`.
- **A clock of two states.** `RelativeClock`: derive that a record with the light and the heavy state is prepared, and what restores it after a reading. No passive reading exists
  (`ClockParts.no_passive_beat`). It would change the electron's bill from `1` to `1 + q` (ParticleConstants `UnitSources`).
- **One Hamiltonian for rest, motion and clock.** The coin `1` gives the electron's phase with the tick `1/43`, but a negative coefficient of motion
  (`RecordMotion.electron_speed`) and a hop that is 43 times too slow for light (`record_tick`). The gap `1/43` agrees with light in one tick (`one_tick`) but is
  not the coin. Both are cases of one number, the hops in an update (`HopsPerUpdate.gap_is`), and for many hops the negative coefficient is gone (`fine`). Derive which one the record has, or a coin that changes with the momentum so that `c² = 1` with a gap.
  `RecordWays.walk_holds_record` shows what such a coin has to do: keep the detuning fixed as the momentum changes. Then the walk is the two-wall record.

- **Clock calibration histories.** Admit the four equally counted histories, identify and price the two local registrations, and place the coherent pulse on the same clock (`RootClockCalibration`).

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
