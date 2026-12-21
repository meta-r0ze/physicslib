# HadronAction — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises). Prices and rows are in the
[HadronConstants TODO](../HadronConstants/TODO.md).

Built: nucleon, π⁰, π⁺, K⁺, K⁰ (executions, induced wholes, persistence, six pillars, derived
bindings for π and K, refresh inventories). See OVERVIEW.

## 1. Executions still to build

- **Λ.** Closed, so it uses the cover binding (`coverBinding_coherent`) and the n-line clock
  (`PionExecution.lineExecution`). Derive which neutron services survive replacing a light d by s
  and its binding/service word.

## 2. Operations still to derive

- **Kaon u→d owner (2026-12-20).** The seven line owners are now split canonically by
  `KaonIndex = Fin χ ⊕ Fin σ`: `Fin χ` is the two colour-singlet constituent lines
  (`lightLine`, `strangeLine`) and `Fin σ` is the s̄ direction-register lines
  (`constituentLines_card`, `registerLines_card`, `kaon_lines_partition`,
  `kaonIndex_card_occupancy = mesonOccupancy 1`). Under u→d only the light constituent line
  changes: the extra closing orientation is one boundary stream at `streamPrice = π` per refresh
  (`kaon_u_to_d_light_only`, `kaon_u_to_d_only_light_line`). The moving s̄ already covers both
  time orientations (`cover_sbar`, `sbar_already_covers_d_extra`), so d's second orientation
  reaches no s̄ register line; the register count is `σ` independently of the light flavor. The
  local price is `π` per extra light d, not the stored ~16.70 m_e slope; no value was changed.
  Open: the shared binding/charge-load/hold/charged-return recheck listed in HadronConstants TODO.
- **s̄ direction-register service word.** State, update, tick and owner of the register on the
  kaon's σ lines (`StrangeCarrier`; see §4).
- **Nucleon u→d.** `NucleonContent` gives one extra closing orientation / boundary stream
  (`u_to_d_stream_increment_card`). The rest-slot gain 2→4 is the same change, not a second
  operation: `HadronForm.restSlots` is 2 spin states × `closingOrientations`. Open: whether the
  extra orientation is billed once (one stream, π) or once per held spin state, which waits on
  the joint spin record (HadronConstants §2).
- **Nucleon service assignment.** Determine the u,d phases and which of the 11 lines
  implements electric refresh, outlet load, wire flux, colour, repairs and pair spin.
  Identify the gross paid event reused by the proton electric hold, if any.
  Distinguish the neutron half-support allocation from a boundary stream.
- **Held pair.** Identify the two ports, trusted target, disturbance, repair carrier and
  tolerance. A single coherent port cannot hold an absolute orientation.

Zoom-out (2026-12-19): these are record-level operations on the composite's own 43-tick clock
(`OperationalBilling.Cycle`), not D4 channel services, so they do not wait on ParticleSubstrate
"Channel-service ownership". The seven-line χ/σ split is now in place (`KaonIndex`); the
remaining shared object is the occupation/service word of the s̄ direction register (also
`StrangeCarrier` §4).

## 3. The whole

- **Moving whole.** Derive the collective displacement and its read model.
- **Common schedule.** Derive the refresh schedule on the calibrated root tick before reading
  f = 1/Δ. Count primitive events from one time-tagged inventory. Encoding levels, cone points
  and line equivalents are different counts.
- **Reserve.** Derive the selected intake price and the cheaper alternatives before applying
  `ReserveSelection`, or derive a finite no-spill reserve bound. The 14 reserved lines leave
  headroom; bound nonstationary service debt and unused reserve separately.
- **Footprint to record.** Connect the composite cell counts (`Occupancy`, `NucleonBase`) to a
  record's events (`ClockScale.mass_reading_iff`, E8Action `ModeRecord.tick_forced`). Relate the
  cone bill to the corrected row without duplicate charges.

## 4. Occupation of the substrate counts (from HadronSubstrate)

- **Direction register (`StrangeCarrier`).** State, update, tick and owner. HadronConstants uses
  it for `strangeStep` and its factor 1/2. A register count is not an occupation.
- **Cell budget (`Units`).** Which record the cell budget `line + upkeep` describes, and that the
  record occupies it. The largest allowed line phase does not prove saturation.
- **Occupancy.** The persistence predicate and the cell-placement map behind the minimum room.

These are services on the refresh; see ParticleSubstrate TODO "Service schedule ownership".

## 5. Closure, reference and binding

- **ClosedHold.** Derive the displacement law and the owned surface behind `Closes`.
  Zero incident flux does not identify `Closes` with a sphere.
- **Reference funding.** Identify the shared interface visit, its four equivalent claimants
  and the gross payment displaced by their use of the maintained reference.
- **Cover reuse.** Identify the four independent stream traversals in the gross cone
  and show the common marker performs their work, including the mode coupling.
- **Binding overhead.** Derive whether the marker reuses occupied phase or requires
  intake beyond the cone. Identify which wire restorations are separate registered events.
