# HadronAction — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises). The mass plan is in the
[HadronConstants TODO](../HadronConstants/TODO.md).

## 1. The whole (main item)

- **Whole model.** Build the nucleon whole as a `PillarNecessity.Model`: collective state, tick,
  readout, update, drift and tolerance, duration floor and feedback. Tie it to the part and
  binding update. Then derive its six pillars. Today `w` is supplied
  (`NucleonInterface.nucleon`).
- **Common schedule.** Derive the refresh schedule on the calibrated root tick before reading
  f = 1/Δ. Count primitive events from one time-tagged inventory. Encoding levels, cone points
  and line equivalents are different counts.
- **Reserve.** Derive the selected intake price and the cheaper alternatives before applying
  `ReserveSelection`, or derive a finite no-spill reserve bound. The 14 reserved lines leave
  headroom; nothing yet bounds the debt.
- **Parts from the slots.** Build the three parts of `nucleon` from the `Nucleon` slots (u, u, d)
  instead of arbitrary `LightParams`, so the closure read by `HadronForm` and the execution
  describe the same parts.
- **Prices to HadronConstants.** `HadronForm.hold`, `covering`, `lineCost` and `template` are
  prices in electron units. Move them to HadronConstants as the start of `CompositeTemplate`;
  the switches (`Closes`, `Charged`, `lineParts`, cover returns) stay here.
- **Footprint to record.** Connect the composite cell counts (`Occupancy`, `NucleonBase`) to a
  record's events (`ClockScale.mass_reading_iff`, E8Action `ModeRecord.tick_forced`). Charge part,
  binding and whole work once.

## 2. Closure, reference and binding

- **ClosedHold.** Derive the displacement law and the owned surface behind `Closes`.
  Zero incident flux does not identify `Closes` with a sphere.
- **Reference credit.** Derive the total, the symmetry and the funding of the −1/D credit.
  `SingletReference` gives the symmetric share only.
- **Covering.** Realize the −πD covering saving as removed work on a common clock and baseline.
- **Binding.** Derive the meson and nucleon binding Protocols and their overheads.

## 3. Mesons

- After the nucleon execution closes, do π⁰: its parts and upkeep. Then the charged mesons:
  occupied line modes and their total demand. Bounds by π do not force full lines.
