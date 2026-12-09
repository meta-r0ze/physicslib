# PMAction — open work

Done results are in [OVERVIEW](OVERVIEW.md) ("Execution", "Necessity and price"). Named postulates
and inputs (Lorentzian signature, complex amplitudes, `AreaLawInput`) are in
[SCOPE](../../SCOPE.md#named-premises).

## Bridge (b): the bottom-up operator to the top-down record

A record's mass is FC's row (done). Its labels (charge, generation, address) come from the walk;
the internal labels (charge, species) are in place (KA `RecordLabels.record_labels`).
Shared with PMKAutomaton and PMElementaryParticles; the KA intertwiners are listed in the
[KA TODO](../PMKAutomaton/TODO.md#bridge-b-the-walks-labels-onto-a-record). PMAction owns no open
bridge item.

## Records

- **EP's ring-program screen.** EP `ProgramWitness` and `EPSpine` state pillar conditions on a
  supplied firing ring. With the catalogue-to-record map (FC `RowRecord`, done for the leptons),
  replace them by the record's execution theorems or retire them. (KA `SectorPillars`' survival screen
  is retired; Decay `SectorStability` is a threshold ledger, not a pillar screen.)

## Composites

Line additivity is KA `LineCount.independent_lines_add`. In place:
the muon and tau with their bindings and credits (FC `RowRecord`), `π⁺` and `K⁺` as full lines plus
one binding line and `π⁰` as two lines whose binding fits their slack (Hadrons `MesonLines`), one
cell as one minimal defect (`MesonLines.cell_is_minimal_defect`), the booking
(`ModeRecord.compositeBooking_eq`), the whole as the parent component of the joint update
(`Execution.HandoffUpdate`).

- **Remaining instances.** Atoms `System`; the nucleon's labels (its whole is
  `HandoffUpdate.closed` for the proton and `ofWidth` with the beta width for the neutron). Each owes its overhead, labels and transfer law from its own update. For
  colour, the overhead's bound is `AreaLawInput`.

## Loop bridge (with Decay)

The decay's one-loop rate on the substrate (Decay TODO, bridge track B4): the vertex kernels and
their limit are done (`MassiveKernel`, `ShiftedKernel`, `ShiftedZone`, `SubstrateLimit`, `LoopWard`,
`InclusiveRate`). Open: the real-emission numerators with `StateCounting.phaseSpace_tendsto`, and the
joint limit (spacing and volume) in the soft-photon region.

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
