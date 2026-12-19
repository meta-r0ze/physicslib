# HadronAction — checked declarations and physical obligations

HadronAction is the composite's own execution: what the parts, the binding and the whole do, before
any mass is booked. Masses and spectrum are in [HadronConstants](../HadronConstants/OVERVIEW.md).
Open work is in [TODO](TODO.md).

| Module | Checked content | Additional physical obligation |
|---|---|---|
| `ElectricReader` | `quark_balance`, `meson_read_tie`, `shell_reading`, `shell_discount` | local electric registration and its payer |
| `LightContent` | unsigned light d and conjugate count across the catalogue | content price |
| `HadronForm` | catalogue switches (`Closes`, `Charged`, `lineParts`, signed `downContent`), cover returns and the pair-run identity, support dimension of closed/open holds | physical closure, half-step service and ledger allocation |
| `ClosedHold` | `admitted_covers`, bounded `regulates_forced`, cone cardinality | physical displacement law and owned surface; zero flux alone is insufficient |
| `NucleonInterface` | conditional cone allocation, phase partition and capacity bound; label identities; zero-incident transfer | light parameters, whole, capacity and readout |
| `EventPassages` | owner/constituent passage counts and conditional event probabilities | physical crossing admission and independent weights |

The execution exposes switches and cover returns. The prices for the hold,
line parts and covering live in [CompositeTemplate](../HadronConstants/CompositeTemplate.lean).

## What the composite frame actually supplies

`PersistenceMechanics.Execution.CompositeExecution` contains admitted part executions, a binding
Protocol, an interface and a separate whole execution. Parts may be multi-line; the structure
does not bound each intake by pi. `slack_le` and `own_capacity_needed` are one-line special cases.
`slack_le_budgets` and `own_capacity_needed_budgets` use the sum of arbitrary part intake budgets.
`total_demand_le_capacity` states the exact account: part demands plus additional interface
work fit total part intake plus interface capacity.

The whole's `PillarNecessity.Model` is a field, not a theorem derived from its parts. In
`NucleonInterface.nucleon`, `w` is supplied and `nucleon_persists` requires `w.Persists`.
`HandoffUpdate.closed` is a split-weight identity; it is not the missing six-pillar hadron
instance. Neither the type nor `whole_pillars` forces zero whole demand, a mass ledger, or a spin
readout. The physical ownership and common currency of those demands have to be specified. There is
also no field deriving the whole's update/readout from the part tuple and binding or identifying
their physical clocks. A scalar phase partition does not fill that missing dynamical link.

The support tier in ParticleConstants, "line", is distinct from one principal-phase line. Under the additional
identification theta = ParticleConstants row / Delta, the strange, charm and bottom rows exceed one line.
ParticleConstants `ReadoutScale` preserves common-scale colour ratios; colour isolation does not prove that
constituent work vanishes or that an external probe must read M/3.

`NucleonInterface.slot_catalogue` identifies the ordered colour slots with
the composite used for closure. `slotNucleon` uses one mass and motion per
quark type. The general allocation still serves `NeutronTransition`.

## What the parts derive for the whole (review 2026-12-18)

| Pillar | Derived from the parts | Still an input |
|---|---|---|
| Capacity | `Closes` from the quarks' closing orientations; closed holds an area (Δ² cone), open holds lines (`ClosedHold`, `closed_hold_card`); Δ phase per tick (`nucleon_phase`); interface capacity above 10π (`nucleon_binding_capacity`) | Capacity value, part masses |
| Map | Triality readable for three parts, not one (`three_parts_total_readable`); a closed composite holds no orientation (`heldReading_forced`); cover returns 2 closed, 1 open | Drift and tolerance of the whole |
| Protocol | A closed composite's binding is its coherent cover binding (`coverBinding_coherent`; used by `closed_nucleon_persists`, `proton_neutron_bindings`); −πD is the ud pair's run (`residual_is_pair_run`) | None for closed composites |
| Margin / interface | Zero incident colour flux admissible (`no_flux_admissible`); a charged proton's flux shells have no cost floor (`proton_flux_no_floor`); the whole at rest is viable in its site cell (`wholeAtRest`) | Boundary response |
| Toll | An event on a coloured part moves two records: G² (`EventPassages`); the whole at rest has a one-tick floor (`wholeAtRest`) | The whole's registered step word (ParticleSubstrate TODO, registration step word) |
| Governor | The whole at rest has a unitary update, gain exactly one (`wholeAtRest`, `UnitaryPillars.feedback_governor`) | None at rest |

`proton_neutron_persist_at_rest`: parts from the slots, binding from closure, whole at rest
(the rest execution of E8Action `RestExecution`). Correction (2026-12-19): `wholeAtRest` is an
independent whole field, not the canonical induced whole. PersistenceMechanics
`Execution.InducedWhole` derives the whole from a lumpable readout of the parts (`ofCoarse`,
`WholeLinked`; precedent ParticleAction `Transfer.FirstTransfer.linked`) and proves the whole's
coarse-changing work is a reading of the parts' own bills, never an added bill
(`coarse_work_by_local_owner`). That theorem, not a reading, is why the whole's phase is not
booked. Replace `wholeAtRest` by an induced whole (HadronAction TODO).

`nucleon_phase_partition` holds by construction: the interface overhead is defined as
`max 0 (Δ − Σ part demand)`. It records the booking; it carries no physics.

## Nucleon whole: pillar and operational-action map

The detailed table, ownership audit and reproducible candidate tests are in
`tools/hadron_action_report.md` / `tools/hadron_action_tests.py`. Here “in Lean” is conditional
on the supplied `w` and `w.Persists`; no nucleon-specific whole execution is constructed.

| Whole pillar | In-Lean slot / necessity | Cited reading; open physical object |
| --- | --- | --- |
| Capacity | `w.model.intake`, `demand`, `reserve_step`; `whole_pillars` | Cone/ledger phase; actual whole intake, reserve and work-debt readout open |
| Margin | `viable`, `radius`, `trace.position`; `whole_pillars` | ClosedHold displacement support; robust collective viable neighbourhood open |
| Map | `reference`, `recordBound`, `mapGain`, `drift`, `record_step` | Joint held orientation; actual restoration update, drift and tolerance open |
| Protocol | `w.model.protocol`, coherence in `w.Persists` | Separate binding coherence exists as an input; physical whole coupling open |
| Toll | `tollFloor`, `AllowedDurations`; `whole_pillars` | Root record tick is calibrated; whole transition and primitive phase price open |
| Governor | `gain`, `capped`, `feedbackBound`, `feedback_step` | Uniform cycle credit is not feedback; nucleon observable and recurrence open |

| Interface rule | In-Lean conditional instance | Open physical identification |
| --- | --- | --- |
| Capacity partitioning | `nucleon_phase_partition`, `total_demand_le_capacity`: part plus additional interface demand | Cone phase vs final ledger, whole work and complete primitive ownership |
| Reversible encoding | Relative labels, `reads_up_to_shift`, invariant three-part triality | Joint colour/spin metadata and its paid restoration operations |
| Impedance matching | `no_flux_admissible` at incident zero | Boundary response/price and the named proton/neutron coefficients |

## Numbers to keep in view

- Literal K = 1849 cone points at c = tollTerm per tick gives 0.000509644 per tick, against the
  proton ledger phase 42.701225: the cone count is not the operation inventory.
- The proton and neutron ledgers occupy 13.59 and 13.61 line equivalents of 14 πΔ lines per
  refresh (headroom 55.1 and 52.6 electron units). The Δ ledger is 18.09 lines of 19. These are
  reservation gaps, not a derived reserve.
- `pion0_phase_partition` books the π⁰ mass once, with overhead 2·upkeep/Δ.

Details and candidate tests: `tools/hadron_action_report.md`, `tools/hadron_action_tests.py`.
