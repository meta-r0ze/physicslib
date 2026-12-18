# HadronSubstrate — open work

Results are in [OVERVIEW](OVERVIEW.md). This library holds counts. Their execution is in the
[HadronAction TODO](../HadronAction/TODO.md); the mass rows are in the
[HadronConstants TODO](../HadronConstants/TODO.md) (plan of 2026-12-18).

## Counts that need an occupation law

- **Direction register (`StrangeCarrier`).** Derive the occupation of the strange carrier's
  direction register: state, update, tick and owner. Then derive `Units.strangeStep` and its
  factor 1/2. A register count is not an occupation. Do not select the factor by a φ comparison.
- **Cell budget (`Units`).** Show which record the cell budget `line + upkeep` describes, and
  that the record occupies it. The largest allowed line phase does not prove saturation.
- **Occupancy.** State the persistence predicate and the cell-placement map.

## Toll, Margin and Governor

- **One owner for cell Toll and Margin.** Show whether the cell Toll and Margin terms and the
  ParticleConstants reflection series and provision Margin price the same work. Equal pillar
  names are not a conversion.
- **Cone.** Show whether the cone's causal reach and its held region are one constraint on the
  same work (Margin and Capacity) or two rows.
- **Toll floor and Governor (`TollGovernor`).** Connect the boundary event to an admitted
  transition and its clock. Supply the feedback observable for Governor. The emission weight is
  an event fraction, not a duration floor; a uniform cycle credit is not feedback.

## Currents and slots

- **Axial and spin-flavour coefficients.** Derive the current behind `AxialCount` and
  `SpinFlavor` and its coupling to the whole spin record.
- **Slots.** Merge `Nucleon`'s slot types into `Composite` when a second execution needs them.
