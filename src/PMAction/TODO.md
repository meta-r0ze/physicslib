# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Bridge (b): the bottom-up operator to the top-down record

A record's mass is FC's row (done). Its labels (charge, generation, address) come from the walk.
Shared with PMKAutomaton and PMElementaryParticles; the KA intertwiners are listed in the
[KA TODO](../PMKAutomaton/TODO.md#bridge-b-the-walks-labels-onto-a-record). Owned here:

- **Wilson-root Hamiltonian.** Its Economy, flavour-to-wall and address intertwiner, and the charge
  readout.
- **Wall generator.** The directed generator against the odd root-seed obstruction
  (`WallRest.directed_generator`, KA `WallBridge.directed_not_root_seed`), and the beta-event
  execution.
- **Toll and Protocol frequencies from a record.** System 2's `f_TOL` and the Protocol successor's
  address set, from the record's update acting on vertex configurations (legs, interaction
  direction, target address). A record has no vertex label space yet (`Execution/DefectPrice`).

## Records

- **Margin reading.** "The record is its site" (`RestExecution.viable_is_site_cell`) is the one
  pillar of the record still resting on a reading.
- **Vacuum cell line count.** From the substrate: two lines for the gauge service
  (Constants `VacuumCellService`), sixteen channels for the payload (`BalancedAvailability`).
- **Local pillar screens.** EP `ProgramWitness`, KA `SectorPillars`, Decay `SectorStability` define
  their own pillars. With the catalogue-to-record map (FC `RowRecord`; done for the leptons), turn
  each screen's supplied hypotheses into theorems of the entry's record, or retire the screen.

## Composites

Line additivity, which the muon and tau composites need, is in the KA TODO (`LineCount`, `hadd`).


- **The reference credit `-chi` as a Reversible Encoding term** of the muon composite. (The
  binding Protocol and its `-pi chi` are in place: FC `RowRecord.muon_stream_binding_holds`.)
- **The tau composite.** At least 26 lines: the muon's lines plus two `Delta^2` coordinates of
  fourteen lines each (FC `RowRecord.tau_binding_holds` has the binding).
- **A composite's booking.** Its lines' Tolls plus the interface's (`ModeRecord.recordBooking_toll`
  is the one-record case).
- **The whole's record from the joint update.** The surviving candidate is the parent's survival
  amplitude (the part of the joint state not yet handed off; hazard Decay `MuonDecay.tickCost`). Derive it
  from the joint update of the lines and the open channel.
- **Interface instances.** Hadrons cones and meson budgets, Atoms `System`: each owes its overhead,
  labels and transfer law from its own update. For colour, the overhead's bound is `AreaLawInput`.

## Minor

- **Cutoff remainder, outer zone.** `FiniteKernel.shell_finite` bounds the finite one-loop kernel in
  the ball `a^2|k|^2 <= 6`. Open: the continuum tail `|k| > M` (`pi^2 a^2/6` at the edge) and the
  lattice's outer zone `a^2|k|^2 > 6`: a lower bound on `LeadingLog.symbol` away from the origin,
  with `Sum_r (1 - cos r.x) = 2 (12 + Sum c_i^2 - (Sum c_i)^2)`, `c_i = cos x_i` (checked
  numerically). The zone must be D4's Brillouin zone (the 24-cell of the dual lattice), not the cube
  `[-pi, pi]^4`: the sum vanishes at the cube's corners, where `1/symbol^3` is not integrable. Both
  remainders are `O(a^2)`.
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
