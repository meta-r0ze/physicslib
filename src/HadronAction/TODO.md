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
- **Nucleon interface lines.** Realize the interface line visits as local updates with bounded
  work debt. 14 lines force only S ≥ 43 − 11π per tick (`InterfaceBilling.line_range`); S decides
  which operation's price carries the content. Identify electric return reuse, wire flux, colour
  refresh, repairs and pair-spin operations, and link them to content, repair domains and the
  Toll currency.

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
  headroom; nothing yet bounds the debt.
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
- **Reference credit.** Derive the total, the symmetry and the funding of the −1/D credit.
  `SingletReference` gives the symmetric share only.
- **Covering.** Realize the −πD covering saving as removed work on a common clock and baseline.
- **Nucleon binding overhead.** The closed binding is coherent (`coverBinding_coherent`); its
  overhead is not derived.
