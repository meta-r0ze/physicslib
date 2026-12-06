# PMAction — open work

## Major

- **Admission (shared with PMKAutomaton and PMElementaryParticles).** Four items ask the same thing:
  tie an abstract operator to an admitted, occupied, persisting configuration. Survey and a shared
  definition: see Execution below.
  - Native admission: instantiate the root-kernel envelope with physical invariant features, the
    clock/reference symmetry representation and a required occupied configuration
    (`GeneratorConstraints.Data`, `Admissible`; downstream `GeneratorConstraintBoundary`).
  - Wall and wire inputs: derive the detuning, carrier transfers and paid flag schedule that enter
    `DetunedWire.detunedWireOperator` and `TollAmplitude.weightedFlagCost` for a specific persistent
    configuration. Establish the physical generator/mode identification with `WallExchange.H2`:
    `WallRest.directed_generator` proves the conditional scaled Hamiltonian identity, but downstream KA
    `WallBridge.directed_not_root_seed` proves the existing odd root-seed obstruction. Derive the
    beta-event execution and calibration before reading its attempt probability as classical turn
    workload.
  - Amplitude spectrum link: relate the downstream Wilson-root additive Hamiltonian to an admitted
    finite ordered tick and occupied sector. Supply its Economy/flavour-to-wall/address intertwiner and
    downstream charge readout before using the cyclic zero mode as a physical reference or particle
    identification.
  - Occupied program accounting: for a record, visits and valuations are derived
    (`ModeRecord.recordBooking_eq`: one visit per tick, flag `sin^2(E tau / 2)` of the one-tick
    update). Open: the physical resource (toll) per visit, and programs other than a single record.
- **Complex amplitude.** Derive the complex amplitude structure from substrate persistence instead of
  entering it as a modelling premise; the finite gauge measure has site-reflection positivity. Blocker:
  no selection principle fixes the complex structure, and the MassGap branch covers only the
  distinction substrate, not a continuum relativistic gauge theory (see
  [MassGap/README.md](MassGap/README.md)). The Lorentzian signature is the Substrate premise
  `SignaturePostulate` (PMSubstrate TODO); Action inherits it.

- **Gauge layer at its derived coupling.** `GaugePriceScale` fixes `β = 1/2` on `Re tr(1 − U)`
  (`β_W = N/2`). Open: the area law (Wilson loops decay with area) at this `β` on the D4 triangle
  lattice. This is the flux floor of `PersistenceMechanics.FluxShells` for colour (EP TODO,
  confinement). Feasibility (2026-12-06): at `β = 1/2` the fundamental character coefficient of
  `exp(β Re tr U)` on SU(3) is `u = 0.093` (Haar Monte Carlo), so the leading-order string tension
  `-ln u ≈ 2.4` per plaquette is positive. A proof is out of reach of the existing machinery:
  `MassGap`'s polymer criterion (`SlabGap`, `√q ≤ 1/(16 (D+1)^2)`, `D = max(k,4)(m + 8Δ)`) with
  triangles (`k = 3`), D4 degree `Δ = 24` and 8 or more triangles per link needs a parameter near
  `1e-14`, about 13 orders below `u`. Options: a sharper strong-coupling bound adapted to D4
  triangles, or the area law as a named lattice input.
- **Composite interface (Paper III): shape done.** `Execution.CompositeExecution` carries an
  `Interface` (overhead paid from the parts' slack; labels read relative to a reference part,
  `reads_up_to_shift`, `single_part_reads_nothing`; boundary transfer `Admissible`) with
  `unbounded_overhead_not_persists`. Open: instances (Hadrons cones and meson budgets, Atoms
  `System`), each owing its overhead, labels and transfer law from its own update; for colour the
  overhead's bound is the area-law item above.

## Minor

- **Cutoff remainder, outer zone.** `FiniteKernel.shell_finite` bounds the finite one-loop kernel in
  the ball `a^2|k|^2 <= 6`. Open: the continuum tail `|k| > M` (`pi^2 a^2/6` at the edge) and the
  lattice's outer zone `a^2|k|^2 > 6`: a lower bound on `LeadingLog.symbol` away from the origin,
  with `Sum_r (1 - cos r.x) = 2 (12 + Sum c_i^2 - (Sum c_i)^2)`, `c_i = cos x_i` (checked
  numerically). The zone must be D4's Brillouin zone (the 24-cell of the dual lattice), not the cube
  `[-pi, pi]^4`: the sum vanishes at the cube's corners `(+-pi, +-pi, +-pi, +-pi)` (lattice-equivalent
  to the origin), where `1/symbol^3` is not integrable. Both remainders are `O(a^2)`.
- **Polarization continuum matching.** Compare the normalized primitive-period response tensor
  (`PrimitivePolarization`) with the continuum shell through its transverse large-volume and regulator
  limits. Sharpen the lattice remainder bound enough to compare it with
  `tools/lattice_polarization_check.py` at fixed spacing.
- **Further field limits.** Establish joint-limit and operator-domain control for the integrated gauge
  Hessian, mode and domain control for the real-space PDE limit, the full real-space fermion field and
  interacting-field estimates.
- **Carrier spectrum and radius certificate.** Certify the lowest positive level of the full
  216-dimensional operator and the spin-up rms radius in Lean. The existing exact subspace and radius
  calculations are in `tools/carrier_mode_exact.py` and `tools/carrier_rms_certificate.py`.

## Execution (`Execution/`): records, interfaces, transitions

About 30 items in ten TODOs ask for an "admitted", "occupied" or "executed" object. They sort into
three layers (checked results: OVERVIEW, "Execution"):

1. **Records.** One object's own execution read as a six-pillar `PillarNecessity.Model` with
   `Persists` proved (`AdmittedExecution`, `ModeRecord`). Instances: `RestProtocol.restRecord`,
   `MovingRecord.lightRecord`.
2. **Interfaces.** Between a composite and its parts, or between subsystems, Paper III's three nested
   rules (`PersistenceMechanics`): overhead within capacity (`CapacityPartitioning`), parts encoded
   relative to a reference (`ReversibleEncoding`), transfer within reserve at the boundary
   (`ImpedanceMatching`). An interface has no record of its own; it has an overhead, an encoding and
   a transfer law. `CompositeExecution` carries this as an `Interface`.
3. **Transitions.** One execution handing off to others (`TransitionExecution`): the pillar the
   `before` record lacks, the carry, what it conserves. A transition that opens or closes a binding
   is an interface change.

Running through all three: a selection or a bound needs a positive price floor
(`FloorSelection`, `Hierarchy`, the Toll duration floor, `PersistingSelection`, the flux floor).

| Object | Layer | Items (library) | What is open |
| --- | --- | --- | --- |
| Fermion mode | record | on-site coin and occupied mode, `TypedModes`, carrier/spin/address intertwiner, rest-mode preparation, maintained reflector, covariant vacuum (KAutomaton); native admission, wall and wire inputs, Wilson-root Hamiltonian link (Action); sixteen-channel content, mode admission, scalar Higgs mode (EP) | the calibration chain below; the preparation selecting the occupied mode |
| Vacuum cell | stationary record (no drift: `ModeRecord.stationary_fixed`; its model is `PersistenceMechanics.StationaryNecessity`: Capacity and Toll necessary, and sufficient with a tick floor), with Capacity Partitioning for its budget | phase-account footprints and cell ledgers (Substrate); `CommonResponse.bookedCapacity` (Action); scalar-interface reserve and service rates (Constants) | the cell's intake and demand per tick from its ledgers (Constants `RequirementTable`, `BalancedAvailability`; Substrate footprints and cell ledgers); the toll per visit (`ModeRecord.recordBooking_eq` gives visits and flags for a record) |
| Colour | interface | colour-record evolution and isolated-colour failure (KAutomaton); isolated colour non-singlets (EP); "colour record has no owned boundary" (FC) | not a record statement: colour is unreadable without a partner (Encoding) and an isolated source's overhead has no bound (Partitioning, `FluxShells`); open: Gauss's law in the links' representation basis, the area law at `β = 1/2` (Major item above) |
| Composites | interface | occupied proton and neutron cones (Hadrons); `System`, `SystemTower` (Atoms) | the binding as interface data (overhead, relative encoding, boundary transfer) |
| Currents and decays | transition | Q/B/L at vertices (EP); external states and currents (Decay); charged-current contract (Flavor); typed-sector admission for decay (KAutomaton); `DecayChannel` (PersistenceMechanics) | per transition: the missing pillar (the muon's is Margin, Decay `MuonTransition`), the carry from the charged-current operator, what it conserves |

- **Fermion mode (the record).** Light mass per generation: the lightest moving mass is a price
  floor (`PersistingSelection`; the wire's resonance null mode cannot persist in motion,
  `MovingRecord.null_mode_decoheres`). Open, one calibration chain: the floor's value per protocol
  (candidate: FC's electron Margin floor, one event per refresh); `k/K` for the two heavier singular
  values (`tools/protocol_readout_scan.py`); the tick duration `tau`, from `m_e tau = 1/Delta`
  (`RestExecution.electron_phase`). A uniform one-leg lift fails (`tools/resonance_lift_scan.py`:
  e `4.9/43`, d `19.1/43`, u `0.62/43`). Chain check (`tools/calibration_chain_check.py`): fitting
  `s` to `m_mu/m_tau` and the lift to `m_e/m_tau` only re-expresses the lepton data (lift `x k` nearly
  constant); it becomes a test once one of `s`, `k/K`, the floor is derived. Already derived:
  `k/K = alpha/2` (`PersistenceSelections` 1, free spectator ports, equal legs), the coherent
  reading (selection 2: masses are singular values), the class-blind other wall `kappa_O = 1`
  (`CarrierAdmittance.uniform_hop`) and the resonance. Left: the heavy-label weight `s` per protocol
  (a Toll on the node legs only, `EventRequirements.node_toll_raises_heavy`: `s = s_0 exp(T/2)`).
  A Toll linear in signed `Y_R` has no mechanism: flag Tolls are even in the hypercharge
  (`ProtocolFlagCosts`, flags `sin^2` of the hypercharge phase, `|Y|` in ratio d:u:e = 1:2:3), and no
  function of `|Y|` alone orders e < d < u. The live form is EP `ProtocolFlagCosts.survival_ladder`:
  `w1` lepton-only readouts (step `pi/2`) and `w2` full readouts (`3 pi/2`) per cycle give
  `T_e - T_d = 3 w1/4`, `T_d - T_u = w2 - w1/2`. The fitted `s` need `w1 = 2.92-2.98`,
  `w2 = 4.43-4.46` (data, not derived; own-event accounting and Economy give one readout each,
  `EventRequirements.own_event_tolls`, so the extra readouts need a source). Then the floor and
  `tau`. Also open: the preparation selecting the occupied mode.

Pillars of the record still resting on readings (OVERVIEW, "Execution"): "the record is its site"
(Margin) and one line per record (Capacity). The principal branch `pi` (Capacity's budget, Map's
tolerance) is derived from the flag readout (`ModeRecord.principal_range`); Map's drift and gain
bound and Margin's cell are derived. Next, in order: (1) a composite instance with a real
overhead, labels and transfer law (a hadron cone; capacity step done, Hadrons `NucleonInterface`); (2) the calibration chain (`s`, floor, `tau`).
