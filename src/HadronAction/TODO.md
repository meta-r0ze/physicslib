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
  Extend the inventory to π, K and Λ with their own part executions.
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
  is part phase; π⁺ has the same parts plus one interface line carrying
  `chargedReturns` − (σ−χ)α/χ = 8.989 (`CompositeTemplate.pion_charged_returns`).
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
  (`openPairBinding_coherent`). Open: the nucleon binding overhead and strange-meson binding
  Protocols (K's s̄ exchange/service word).

## 3. Mesons

- π⁰ execution built with its derived binding (PionExecution: induced whole, `openPairBinding`,
  `pion0_linked`, `pion0_pillars`). The cover binding is excluded (`open_cover_not_coherent`).
  Open: π⁺'s interface line (π⁺ shares the light pair binding), then charged mesons' net-flux
  local update. K: the moving s̄ line and its service word; the strange exchange is not the light
  `unitShare` flip.
