# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Bridge (b): the bottom-up operator to the top-down record

A record's mass is FC's row (done). Its labels (charge, generation, address) come from the walk;
the internal labels (charge, species) are in place (KA `RecordLabels.record_labels`).
Shared with PMKAutomaton and PMElementaryParticles; the KA intertwiners are listed in the
[KA TODO](../PMKAutomaton/TODO.md#bridge-b-the-walks-labels-onto-a-record). Owned here:

- **Toll and Protocol frequencies from a record.** The label spaces are on the refresh (KA
  `VertexTicks.record_toll`: legs = active-tick services, uniform for every labelling; target =
  axis × tick cell). Open: the record update acting on these configurations, so that the keeping
  filter and the Protocol successor come from the update, not from System 2's filter.

- **Finite-tick remainder at the physical tick.** `Execution.TickSplit.tick_second_order` proves
  the `O(tau^2)` remainder, but its constant is crude: at `tau = 1/43` the bound is about `31.8`,
  above the trivial bound on a difference of two unitaries, so it says nothing at the physical tick.
  Numerically the remainder is about `13 tau^2 = 0.007`. Open: per-factor constants (`‖H_0‖ <= 4`,
  `‖D_j‖ <= 2`, second-order terms `Sum_{i<j} ‖X_i‖‖X_j‖`) giving a bound well below `1` at `1/43`.

## Records

- **Margin reading.** "The record is its site" (`RestExecution.viable_is_site_cell`) is the one
  pillar of the record still resting on a reading.
- **Vacuum cell line count.** From the substrate: two lines for the gauge service
  (Constants `VacuumCellService`), sixteen channels for the payload (`BalancedAvailability`).
- **Local pillar screens.** EP `ProgramWitness`, KA `SectorPillars`, Decay `SectorStability` define
  their own pillars. With the catalogue-to-record map (FC `RowRecord`; done for the leptons), turn
  each screen's supplied hypotheses into theorems of the entry's record, or retire the screen.

## Composites

Line additivity, which the composites need, is in the KA TODO (`LineCount`, `hadd`). In place:
the muon and tau with their bindings and credits (FC `RowRecord`), `π⁺` and `K⁺` as full lines plus
one binding line (Hadrons `MesonLines`), one cell as one minimal defect
(`MesonLines.cell_is_minimal_defect`), the booking (`ModeRecord.compositeBooking_eq`).

- **The whole's record from the joint update.** The surviving candidate is the parent's survival
  amplitude (the part of the joint state not yet handed off; hazard Decay `MuonDecay.tickCost`). Derive it
  from the joint update of the lines and the open channel.
- **Remaining instances.** `π⁰` (two lines not full: its binding fits their slack), the nucleon's
  whole, Atoms `System`. Each owes its overhead, labels and transfer law from its own update. For
  colour, the overhead's bound is `AreaLawInput`.

## Minor

- **Polarization continuum matching.** Compare the normalized primitive-period response tensor
  (`PrimitivePolarization`) with the continuum shell through its transverse large-volume and regulator
  limits. Sharpen the lattice remainder bound enough to compare it with
  `tools/lattice_polarization_check.py` at fixed spacing.
- **Further field limits.** Joint-limit and operator-domain control for the integrated gauge Hessian,
  mode and domain control for the real-space PDE limit, the full real-space fermion field and
  interacting-field estimates.
- **Carrier spectrum and radius certificate.** Certify the lowest positive level of the full
  216-dimensional operator and the spin-up rms radius in Lean (`tools/carrier_mode_exact.py`,
  `tools/carrier_rms_certificate.py`).
