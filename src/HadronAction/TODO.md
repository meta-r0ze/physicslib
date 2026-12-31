# HadronAction — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises). Prices and rows are in the
[HadronConstants TODO](../HadronConstants/TODO.md).

Built: nucleon, π⁰, π⁺, K⁺, K⁰ (executions, induced wholes, persistence, six pillars, derived
bindings for π and K, refresh inventories). See OVERVIEW.

## Two accounts of a nucleon

This library has two accounts, and no theorem joins them.

* **The book.** Lines, visits, returns and the cone for a refresh (`NucleonInterface`, `NucleonInventory`, `HadronForm`, the pions and the kaons). The rows of HadronConstants read this one.
* **The total.** The terms of one pulse and their strengths (`HeldNucleon` to `SpinRoom`). No row reads it.

| Pillar | In the book, at rest | In the total |
| --- | --- | --- |
| Protocol | Closed (`coverBinding_coherent`) | The singlet is held if colours are exchanged (`HeldNucleon.needs_exchange`). The strengths are open |
| Map | Closed for one record at rest. Tolerance and the source of errors are open | Which quark is where, and who reads it, is open |
| Margin | The place is safe (`slot_pillars`). The surface and its neighbours are open | Links hold the quarks together (`Orbit.separated`). The size is open |
| Capacity | Closed given the price of `43` for a tick. Whose work it is, is open | The cone selects no term (`CommonRate`). Open |
| Toll | One tick at least. The prices of the returns are open | Open |
| Governor | Closed at rest (gain one) | Kept by the pulse. A nucleon that moves is open |

**Work the total one pillar at a time**, in this order: Protocol without spin (colour and links alone), Margin (the size), Map, Capacity, Toll, Governor. Spin comes after the size.

## The total of a nucleon

The operations of a nucleon are terms of one total and no visits (`SpinRate`). The terms are the walls of each quark, the hop with its write on a link, the price of a link with colour, the triangles of the links, the exchange of colours, and what sees the spins. `tools/three_quarks.py` leaves out the triangles. The zero of the total and the strength of the colour exchange at one place say nothing (`CommonRate`).

1. **Count in steps of the clock of the links.** Light goes one link in one such step (`E8Action.CoupledStep.speed`), so `t = 1/(4√2)` for a step holds with no choice. What nothing fixes is how many steps fit into one update of the electron ([E8Transitions](../E8Transitions/TODO.md)). So ask first for numbers in which this drops out, as the gap times the size (`SpinRoom.no_pace`) or a mass over a mass.
2. **The price of a link at strong fluxes.** It is `8/3` for a step with weak ones and `4.74` for one cell alone. The size of a nucleon depends on it: all three quarks are at one place for `0.76` or for `0.95` of the time (`tools/three_quarks.py`). See the [E8Action TODO](../E8Action/TODO.md).
3. **The row of the Δ.** The hop with its write sees the spin, with the right signs (`E8Transitions.SpinWrite`). At one link for a tick it can not give `9/2` lines (`SpinRoom.too_small`), and by number it gives `4 · 10⁻⁵` (`tools/spin_contact.py`). The rows with three lines for a flip rest on a premise that has no reason now (SCOPE, "Pair flip pricing"). Their values stay.
4. **Where does a nucleon get its size?** Say what the radius `4ħ/(m_p c)` measures. The three quarks are at one place or a link apart (`tools/three_quarks.py`).

## π⁰ occupied link

- **Aligned reversal and the colour returns.** As a term of the total the pairs add up (`SpinRate.rate_adds`), and no reversal by a visit is asked for. That each colour return counts for itself is not given: they are alternatives of one pair (`ReturnRate.meson`). So the `9` lines of a flip in a meson need another reason.
- **Pion upkeep.** The two cells' upkeep (3.895 per refresh) is each cell's own non-Capacity terms, not
  colour work. Find its owned operations and the preparation of the relative orientation. A colour
  permutation alone preserves the direct embedding obstruction.

## 1. Executions still to build

- **Λ.** Closed, so it uses the cover binding (`coverBinding_coherent`) and the n-line clock
  (`PionExecution.lineExecution`). Which neutron services stay is settled (HadronConstants
  `HadronTemplate.shared_jobs`, `kept_row`). What s needs to keep all its states is `DΔ` ticks, against `43` for a light part (`ParticleAction.QuarkRoutine`). Derive what the whole does because this part is not free to stay.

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
- **Nucleon items below (parked 2026-12-21, lessons rule).** They need the sub-visit
  operation word (SCOPE): the local operations inside one stationary mode visit
  (`NucleonGross.fractional_visit`, `owner_obstruction`). Work them after that object exists.
- **Neutron content.** No count of ticks gives it (`JointRoutine.nucleon_ticks`, `RestTotal.nucleon_rest`), electricity does not (`ElectricSplit`), and no price of the steps of the clock that counts there and back (`OddQuark.there_and_back`). The extra orientation costs `π`, not `2π`: the boundary step
  (`WallRestPhase.step`) reads position and direction and no spin, so both spin inputs share one phase
  (`ExchangePhase.spin_blind_phase`). Still open: which visit carries it, and the changed gross work or
  saving beyond the fixed cone that produces a net price.
- **Nucleon service assignment.** Determine the u,d phases and the line, tick and
  state update for electric refresh, outlet load, wire flux and repairs. Colour and pair spin are terms of the total and no visits.
- **Held pair.** Identify the two ports, trusted target, disturbance, repair carrier and
  tolerance. A single coherent port cannot hold an absolute orientation.

Zoom-out (2026-12-19): these are record-level operations on the composite's own 43-tick clock
(`OperationalBilling.Cycle`), not D4 channel services, so they do not wait on ParticleSubstrate
"Channel-service ownership". The seven-line χ/σ split is now in place (`KaonIndex`); the
remaining shared object is the occupation/service word of the s̄ direction register (also
`StrangeCarrier` §4).

## 3. The whole

- **Moving whole.** Derive the collective displacement and its read model.
- **Nucleon line decomposition.** Identify the carrier updates inside a priced
  interface visit. Prove their composition gives the recorded rotation and
  their timed prices reproduce the visit. Identify any storage mechanism if
  cone points are serviced on their native slices.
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

These are services on the refresh; see ParticleSubstrate TODO "Registration step word".

## 5. Closure, reference and binding

- **ClosedHold.** Derive the displacement law and the owned surface behind `Closes`.
  Zero incident flux does not identify `Closes` with a sphere.
- **Reference funding and cover reuse (parked 2026-12-21).** Booked as cited readings in
  HadronConstants; their location waits on the sub-visit operation word (SCOPE).
- **Reference funding.** Identify the shared interface visit, its four equivalent claimants
  and the gross payment displaced by their use of the maintained reference.
- **Cover reuse.** Identify the four independent stream traversals in the gross cone
  and show the common marker performs their work, including the mode coupling.
- **Binding overhead.** Derive whether the marker reuses occupied phase or requires
  intake beyond the cone. Identify which wire restorations are separate registered events.

## Uniform-share audit follow-up (2026-12-21)

- `PionExecution.openPairBinding` and `KaonExecution.strangeExchangeBinding` take the numeric
  shares `unitShare` / `halfTurnShare` as couplings without a transitive group proof on the 14
  quark channels. `PionLink` (and `PionMaintenance`) use `unitShare`
  as a mode coupling with no group premise. See `tools/premise_audit.md` §2; no values
  changed.
