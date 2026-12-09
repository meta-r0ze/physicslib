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

## Composites

Line additivity is KA `LineCount.independent_lines_add`. In place:
the muon and tau with their bindings and credits (FC `RowRecord`), `π⁺` and `K⁺` as full lines plus
one binding line and `π⁰` as two lines whose binding fits their slack (Hadrons `MesonLines`), one
cell as one minimal defect (`MesonLines.cell_is_minimal_defect`), the booking
(`ModeRecord.compositeBooking_eq`), the whole as the parent component of the joint update
(`Execution.HandoffUpdate`).

The nucleon's labels: colour read up to shift, charge and baryon number absolute
(Hadrons `NucleonInterface.nucleon_labels`), the proton's electric flux with no floor
(`proton_flux_no_floor`, from `FluxShells.persisting_source_no_floor`).

- **Remaining instances.** Atoms `System` (first case in place: Atoms `HydrogenInterface`; next cases in Atoms TODO). It owes its overhead, labels and transfer law from its
  own update. The nucleon's binding Protocol and capacity value are Hadrons items. For colour, the
  overhead's bound is `AreaLawInput`.

## The charged-fermion line (one line, the aligned-root one)

The decay needs one fermion line meeting Reisz's conditions (Decay TODO; `DecayPremises`). The
E8 line is PMKAutomaton `WilsonRoots.hamiltonian` at `FixedWalk.fixedRates` (all 24 aligned roots,
doublers gapped). PMAction's cubic sine model (`ConcreteFermion.hamiltonian`) is its cubic
restriction (`WilsonRoots.cubic_restriction`: silent roots off, forward and backward rates `1/4`,
reflected momentum). The naive Dirac operator on the D₄ roots without walls has 72 zero classes
per reciprocal cell (checked numerically, 2026-12-08), so the Wilson walls are needed; the zeros
do not match a 16-state generation.

In place (PMKAutomaton `RootFermion`): closed forms (`vector_fixed`, `scalar_fixed`), the wall block
as `Hd` at the root readings (`root_wall_block`), the exact Ward identity (`root_ward`), and no
doublers on the whole zone (`fixed_no_doubler`): Reisz's conditions hold for the line.

1. Fermion energies for the decay's readings: a uniform bound for the light branch
   (`WilsonRoots.energy_branches`) at lattice momentum `a p` with detuning scaling as `a m`,
   in place of `D4Dispersion` for fermion lines (it stays for the photon). In place: the
   squared bound `RootFermion.fermion_energy_sq` and the energy bound itself
   `RootFermion.fermion_energy_uniform` (via `RealEmission.root_close`). Remaining: plug these
   energies into `RealEmission` for the charged lines.
2. `NativeExternal.wall_block` and `SpinorVertex` state the cubic restriction; the decay cites the
   root versions. Keep or retire them with step 3.
3. Retire the cubic sine model as a separate line: its ~30 consumers (`TickSplit`,
   `SignedSpectrum`, `ConcreteSpectrum`, `TypedModes`, `RestPhaseBridge`, ...) state results for
   `ConcreteFermion.hamiltonian`; re-point each to the root Hamiltonian at general rates, or keep it
   only as the named cubic restriction.
4. The clock slice: the photon's Euclidean D₄ time axis and the fermion's tick.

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
