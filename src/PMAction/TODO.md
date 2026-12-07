# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Bridge (b): the bottom-up operator to the top-down record

A record's mass is FC's row (done). Its labels (charge, generation, address) come from the walk;
the internal labels (charge, species) are in place (KA `RecordLabels.record_labels`).
Shared with PMKAutomaton and PMElementaryParticles; the KA intertwiners are listed in the
[KA TODO](../PMKAutomaton/TODO.md#bridge-b-the-walks-labels-onto-a-record). Owned here:

- **Finite-tick remainder.** The ordered tick (`WilsonSplit.momentumUpdate`) is the record's update
  `exp(-i tau H)` to first order (`Execution.TickSplit.tick_first_order`; the wall hop is on-site, KA
  `RecordLabels.onsite_is_domain_link`). Open: a bound on the second-order remainder (the factors'
  commutators) at the physical tick `1/Delta`.
- **Toll and Protocol frequencies from a record.** The label spaces are on the refresh (KA
  `VertexTicks.record_toll`: legs = active-tick services, uniform for every labelling; target =
  axis × tick cell). Open: the record update acting on these configurations, so that the keeping
  filter and the Protocol successor come from the update, not from System 2's filter.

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

- **Cutoff remainder, outer zone.** `FiniteKernel.shell_finite` bounds the finite one-loop kernel in
  the ball `a^2|k|^2 <= 6`. The outer-zone lower bound is now `ZoneBound.zone_lower` and
  `ZoneBound.symbol_zone_lower`: on the D4 Brillouin zone (the 24-cell `|x_i| <= pi`,
  `Sum|x_i| <= 2pi`, not the cube), `Sum_r (1 - cos r.x) >= kappa |x|^2` and
  `symbol a w >= (kappa/6)|w|^2` with `kappa = 6/pi^2`, using `root_cos_sum` and
  `root_sum_s_form`. The sharp `16/pi^2` (and the intermediate `12/pi^2`) remain open. Still open:
  the continuum tail `|k| > M` (`pi^2 a^2/6` at the edge) and integrating `1/symbol^3` over the
  zone minus the ball. Both remainders are `O(a^2)`.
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
