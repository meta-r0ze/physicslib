# HadronAction — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises). The mass plan is in the
[HadronConstants TODO](../HadronConstants/TODO.md).

## 1. The whole (main item)

- **Moving whole.** Derive the collective displacement and its read model.
- **Local service realization.** Realize the interface line visits with actual local
  updates and bounded work debt. Establish which services reuse these visits. Identify electric return reuse,
  wire flux, colour refresh, repairs and any pair-spin operations. Link
  those operations to content, repair domains and the Toll currency.
  π⁰ and π⁺ now have refresh inventories and the π⁺ interface line's symbolic
  colour-return word (`MesonInventory`); K⁺ and K⁰ now have seven-line executions
  and inventory (`KaonExecution`). The per-extra-light-d content is derived as half the owned
  `σ+χ` support (`HadronConstants` `contentPerExtraLightD`, `kaon_content_support`). Open:
  which ticks the nine returns occupy and whether the refresh landing is paid as the ninth
  return; the split of the seven line indices into χ base vs σ register, the s̄
  direction-register local service word, and Λ.
- **Common schedule.** Derive the refresh schedule on the calibrated root tick before reading
  f = 1/Δ. Count primitive events from one time-tagged inventory. Encoding levels, cone points
  and line equivalents are different counts.
- **Reserve.** Derive the selected intake price and the cheaper alternatives before applying
  `ReserveSelection`, or derive a finite no-spill reserve bound. The 14 reserved lines leave
  headroom; nothing yet bounds the debt.
- **Footprint to record.** Connect the composite cell counts (`Occupancy`, `NucleonBase`) to a
  record's events (`ClockScale.mass_reading_iff`, E8Action `ModeRecord.tick_forced`). Relate the cone bill to the corrected row without duplicate charges.

## Part occupancy and where the charged returns sit (2026-12-19)

- Done: the charged returns are interface operations (`ElectricReader.total_charge_not_partwise`
  with `joint_tick_local`, `single_part_reads_nothing` and `coarse_work_by_local_owner`).
- Done for the pions, by the least line count (`MesonLines.pion0_lines`: 2, `pionPlus_lines`: 3)
  and Economy (no unused reserved line): π⁰ has no interface line, so its whole row (264.14 m_e)
  is part phase (`MesonLines.pion0_inventory_row`); π⁺ has the same parts plus one interface line
  carrying `chargedReturns` − (σ−χ)α/χ = 8.989 per refresh
  (`MesonLines.pionPlus_interface_per_refresh_eq`, price link to
  `CompositeTemplate.pion_charged_returns`; local update `MesonInventory.colourReturnCycle`).
- Open for the nucleon: 14 lines force only S ≥ 43 − 11π per tick (`InterfaceBilling.line_range`).
  The total row does not depend on S; S decides which operation's price carries the content.

## Occupation of the substrate counts (from HadronSubstrate, 2026-12-19)

- **Direction register (`StrangeCarrier`).** The occupation of the strange carrier's direction
  register: state, update, tick and owner. HadronConstants uses it for `strangeStep` and its
  factor 1/2. A register count is not an occupation.
- **Cell budget (`Units`).** Which record the cell budget `line + upkeep` describes, and that the
  record occupies it. The largest allowed line phase does not prove saturation.
- **Occupancy.** The persistence predicate and the cell-placement map behind the minimum room.

These are services on the refresh; see ParticleSubstrate TODO "Service schedule ownership".

## 2. Closure, reference and binding

- **ClosedHold.** Derive the displacement law and the owned surface behind `Closes`.
  Zero incident flux does not identify `Closes` with a sphere.
- **Reference credit.** Derive the total, the symmetry and the funding of the −1/D credit.
  `SingletReference` gives the symmetric share only.
- **Covering.** Realize the −πD covering saving as removed work on a common clock and baseline.
- **Binding.** The light open q q̄ binding is derived (`PionExecution.openPairBinding`): its
  coupling is the q↔q̄ symmetric flip share `ChannelShares.unitShare` (the same object as the
  pion content flip, `pion_content_flip_coupling`), and it is coherent
  (`openPairBinding_coherent`). The kaon binding is derived too (`KaonExecution.strangeExchangeBinding`):
  its coupling is `ChannelShares.halfTurnShare = π/14 = CKM.s12` (`halfTurnShare_eq_s12`), the
  same object as the shared kaon binding coupling `−χ·halfTurnShare`
  (`HadronConstants` `kaon_binding_coupling`). Open: the nucleon binding overhead and Λ's
  binding/service word.

## 3. Mesons

- π⁰ execution built with its derived binding (PionExecution: induced whole, `openPairBinding`,
  `pion0_linked`, `pion0_pillars`), refresh inventory (`MesonInventory.pion0_inventory`,
  `MesonLines.pion0_inventory_row`) and empty interface account. The cover binding is excluded
  (`open_cover_not_coherent`).
- π⁺ built: same parts and binding plus one interface line (`MesonInventory.pionPlusExecution`,
  `pionPlus_persists`; row version `MesonLines.pionPlus_persists_row`), line priced at
  `MesonLines.pionPlus_interface_per_refresh_eq` and clock-preserving
  (`pionPlus_interface_preserves_clock`). Its local update is the per-payload colour exchange on
  the nine valid returns (`colourRefreshWord`, `colourRefresh_registered_card`: eight non-refresh
  registrations; `colourReturnCycle` fits three events at ticks 0, 1, 2 and needs at least three
  ticks). Settled 2026-12-19: (i) the ninth return is paid. The charged term is a held count
  (Capacity, "held once per valid return"), not a registered transition count (Toll), and the
  existing rule counts the reference return itself: charm's count is 1, the reference alone
  (ParticleConstants `MassHop.held_return_counts`; `validReturns` contains `r`). So 9, while
  `TickRegistration` gives 8 transitions; the two count different things. (ii) The ticks used do
  not enter any price (`Cycle.retiming_total`), so they are not a premise of the row.
- Kaon result (2026-12-19): `KaonExecution.kaon_held_valid_returns` derives that the moving s̄'s
  held orientation and direction register do not separate colour states, so K⁺ keeps 9 charged
  returns; the binding is `strangeExchangeBinding` (half-turn share, not the light `unitShare`
  flip). Both kaon rows now share the hold/strange-step, binding coupling and charge load, and
  the per-extra-light-d content is half the owned `σ+χ` support (K⁰ 3.5, K⁺ 0; N 3.5, π 0). The
  four old free coefficients (`Dπ`, `−1/√2`, `Dσ`, `−σ`) are deleted and the re-booking is
  committed in the rows; the old measured agreement is lost (K⁰/K⁺ shifts −5.88 / +0.864 MeV,
  ordering reversed). Open: the seven-line χ/σ index split, the s̄ direction-register service
  word, and Λ's content/binding services.
