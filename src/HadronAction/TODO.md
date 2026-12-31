# HadronAction — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises). Prices and rows are in the
[HadronConstants TODO](../HadronConstants/TODO.md).

Built: nucleon, π⁰, π⁺, K⁺, K⁰ (executions, induced wholes, persistence, six pillars, derived
bindings for π and K, refresh inventories). See OVERVIEW.

## The total of a nucleon (first)

The operations of a nucleon are terms of one total and no visits (`SpinRate`). The terms are the walls of each quark, the hop with its write on a link, the price of a link with colour, the exchange of colours, and the exchange of spins with the price `k` of a flip. The zero of the total and the strength of the colour exchange at one place say nothing (`CommonRate`). Three strengths are left: the hop, the link and `k`.

1. **The price of a flip and the price of a link do not fit (first).** In one total three quarks stay at one place only if a link costs `3/2` flips or more. A link costs `16/3` for a tick (`E8Action.ColourPrice`), and `3/2` flips are `14.1`. So one of three things has to go (`Together`):
   * a flip costs three lines in this total. This is "Pair flip pricing" in SCOPE. A rate above one line can not be read off one pulse (`Together.same_step`), so ask first what three lines for one pair are;
   * the three quarks are at one place, in the nucleon and in the Δ. The gap of `9/2` lines and the `5/3` of the axial count both take this;
   * the bill of a link.
2. **Where does a nucleon get its size?** With no price for a flip all three quarks are at one place for `99` parts in a hundred (`tools/quark_orbit.py`). With it a pair and a third quark one link away cost less. Say what the radius `4ħ/(m_p c)` measures.

## π⁰ occupied link

- **Aligned reversal and the colour returns.** As a term of the total the pairs add up (`SpinRate.rate_adds`), and no reversal by a visit is asked for. Left: why the strength of a pair counts each colour return (`3` for two quarks, `9` for a quark and an antiquark).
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
