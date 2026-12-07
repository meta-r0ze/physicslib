# PMAction — open work

## Major

- **Defect price from the record (`Execution/DefectPrice`).** Capacity agrees two ways
  (`capacity_two_ways`). Toll and Protocol are two factors of one price `c₀ f`: the necessity layer
  gives `c₀` and presence, System 2 gives the frequencies (`toll_price_pos_iff`). Open: the
  frequency `f_TOL` (and the Protocol successor's address set) computed from a record. A record has
  no vertex label space; this is the record's update acting on vertex configurations, part of (b).
- **Admission (shared with PMKAutomaton and PMElementaryParticles).** Records now come top-down: an
  FC row gives a record with a derived tick and line count (`ModeRecord.tick_forced`,
  `single_line_iff`; FC `RowRecord`: the electron one line, the muon a composite of five lines). What
  is left of admission is two items; the KA, EP and PMAction admission items are sub-items of them.
  - **(a) Preparation: derived.** Persistence forces one eigenspace and one energy
    (`RayPersistence.persists_iff_single_energy`; within one line one tick is enough,
    `one_tick_iff_of_band`, `ModeRecord.single_line_iff`); zero modes are the vacuum cell's background
    (`ModeRecord.stationary_fixed`, `VacuumCell.reference_persists`); a moving record needs a nonzero
    light mass (`MovingRecord.null_mode_decoheres`); its mass is FC's row. The creating transition's
    carry lands the product on one branch (Decay `MuonTransition.carry_lands_on_a_branch`); its overall
    phase is free (`RayPersistence.persists_smul`); its branch sign is not seen by the record
    (`ModeRecord.flag_branch_symm`) and is the conjugation label. Left outside this library: that
    label from lepton-number conservation (EP, "joint Q/B/L conservation") and the transition
    amplitude (Decay, "bind external states and currents"). The KA items "on-site coin", "maintained
    reflector", "covariant vacuum", "occupied rest mode" and `TypedModes` as the occupied sector reduce
    to (b).
  - **(b) Bridge: the bottom-up operator to the top-down record.** The labels a record carries (charge,
    generation, address) come from the walk; the mass from FC's row. Sub-items: KA carrier/spin/address
    intertwiner (`GenerationIndex`), coordinate/address intertwiner (`GenerationOrientation`),
    scalar-dependent fermion operator and mode intertwiner (`LinkCrossing`), `TypedModes` light
    operator to the EP catalogue; the Wilson-root Hamiltonian's Economy/flavour-to-wall/address
    intertwiner and charge readout here; the wall generator against the odd root-seed obstruction
    (`WallRest.directed_generator`, KA `WallBridge.directed_not_root_seed`) and the beta-event
    execution. Not needed for masses any more: the walk's mass spectrum and factor order (KA
    `FixedWalk.same_order_masses_can_differ`) and the wire's diagonal weights (the wire carries only
    mixing; its detuning and flag schedule are Flavor inputs, `DetunedWire.detunedWireOperator`).
  - Occupied program accounting: for a record, visits and valuations are derived
    (`ModeRecord.recordBooking_eq`: one visit per tick, flag `sin^2(E tau / 2)` of the one-tick
    update); the resource per visit is one registration (`recordBooking_toll`). Open: a composite's
    booking (its lines' Tolls plus the interface's).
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
  `1e-14`, about 13 orders below `u`. A plain surface-counting bound also fails
  (`tools/area_law_surface_count.py`): surface-like triangle sets grow by about 20 per triangle
  (1, 21, 423, 8524, 174510), so `u * 20 ~ 1.9 > 1`; counting would need `beta` below about 0.27.
  The expansion itself is far from its edge (smallest closed surfaces, tetrahedra, weigh
  `9 u^4 ~ 7e-4`). Decision (2026-12-06): the area law at `beta = 1/2` is a **named lattice input**
  (`AreaLawInput`: Wilson loops on the D4 triangle lattice decay with area at `beta = 1/2`), stated
  where the flux floor uses it (EP confinement, `FluxShells` input 2); a proof needs a method sharper
  than counting (correlation inequalities or a renormalization step), not more of the existing one.
- **Composite: the record of the whole.** A composite with its own readout is a persisting object,
  so it needs six pillars as an object (`six_necessary`); Paper III's three rules constrain only the
  interface. `CompositeExecution.whole` carries that record (`not_persists_of_whole`), and a decay is
  a failure there with every part intact (Decay `MuonTransition`). In place for the muon: the open
  channel's cost per tick (Decay `MuonDecay.tickCost`, full width times the derived tick;
  `lifetime_from_ticks`). Out: the whole as one record at its own mass (the muon turns about
  `4.8 > π` per tick, so `single_line_iff` fails; that is why it has lines). Which collective coordinate is
  the whole's record (cheap test 2026-12-06, against "the whole fails with every part and the binding
  intact"): the summed phase of the lines aliases like the single record (out); the interface with
  the binding as viable set never fails, since the binding holds (out); the reference line would fail
  with a part (out). Survives: the parent's survival amplitude, the part of the joint state not yet
  handed off. Its viable set along the channel is a point (Decay `MuonTransition.open_channel_not_persists`)
  and its hazard is `tickCost`. Open: that coordinate from the joint update of the lines and the
  channel, which needs the transition amplitude (Decay, "bind external states and currents").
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
3. **Transitions.** One execution handing off to others (`TransitionExecution`; from a composite,
   `CompositeTransition`): the pillar the `before` record lacks (for a composite: which part, the
   binding or the interface), the carry, what it conserves. A transition that opens or closes a binding
   is an interface change.

Running through all three: a selection or a bound needs a positive price floor
(`FloorSelection`, `Hierarchy`, the Toll duration floor, `PersistingSelection`, the flux floor).

| Object | Layer | Items (library) | What is open |
| --- | --- | --- | --- |
| Fermion mode | record | on-site coin and occupied mode, `TypedModes`, carrier/spin/address intertwiner, rest-mode preparation, maintained reflector, covariant vacuum (KAutomaton); native admission, wall and wire inputs, Wilson-root Hamiltonian link (Action); sixteen-channel content, mode admission, scalar Higgs mode (EP) | the preparation selecting the occupied mode (below) |
| Vacuum cell | stationary record: `Execution.VacuumCell` (lines of intake `pi` per tick, Toll the physical tick; `persists_iff`, `reference_persists`) | Constants `VacuumCellService.vacuum_cell_gauge_service` (the three gauge ledgers: about `4.76` per tick, two lines), `BalancedAvailability.vacuum_cell_serves` (payload) | done; open: the cell's line count from the substrate (two needed for the gauge service, sixteen channels for the payload) |
| Colour | interface | colour-record evolution and isolated-colour failure (KAutomaton); isolated colour non-singlets (EP); "colour record has no owned boundary" (FC) | not a record statement: colour is unreadable without a partner (Encoding) and an isolated source's overhead has no bound (Partitioning, `FluxShells`); open: Gauss's law in the links' representation basis, the area law at `β = 1/2` (Major item above) |
| Composites | interface | occupied proton and neutron cones (Hadrons); `System`, `SystemTower` (Atoms) | the binding as interface data (overhead, relative encoding, boundary transfer) |
| Currents and decays | transition | Q/B/L at vertices (EP); external states and currents (Decay); charged-current contract (Flavor); typed-sector admission for decay (KAutomaton); `DecayChannel` (PersistenceMechanics) | per transition: the missing pillar (the muon's is Margin, Decay `MuonTransition`), the carry from the charged-current operator, what it conserves |

- **Fermion mode (the record).** The masses are already derived, in FC: the Tier Ladder (one
  subsystem per Paper III rule: A Capacity Partitioning, B colour record, C mass interface) gives
  `m_mu/m_e = 206.7683` (-2.3 sigma), `m_tau/m_e = 3477.36` (+0.02 sigma), `mb/ms`, `mc/ms`, `mb/mc`
  within 1 sigma (e8p). The wire `M = diag(s,k,k)(delta + cyc kappa_O) diag(s,1,1)` is a second mass
  model; its open `s` and floor (the "register" question, EP `ProtocolFlagCosts`,
  `EventRequirements`) are what FC's rows imply, not inputs still to find
  (`tools/calibration_chain_check.py`: the fitted `s` and lift have no structure). One canonical
  mass: the light records take their light mass from FC's rows (downstream instances: Hadrons
  `nucleon`, Decay `MuonTransition`); the floor is FC's electron unit (`UnitSubsumption`), which
  `PersistingSelection` and `FloorSelection` explain (the lightest moving mass is a positive floor).
  The wire's role is mixing only (`tools/wire_tier_check.py`): on the resonance its spectrum is
  (0, ~sqrt(2) k, ~s), so its three slots are FC's three tiers, but slot 0 is a zero mode (FC's
  tier-0 unit fills it) and `s` is FC's tau/mu row ratio, which no tier provision gives. Its
  diagonal weights come from FC's rows. The tick is forced: `tau = 1/Delta` electron time units
  (`ModeRecord.tick_forced`, `PMSubstrate.ClockScale.recordTick`). Open: the preparation selecting
  the occupied mode.

Pillar of the record still resting on a reading (OVERVIEW, "Execution"): "the record is its site"
(Margin). Lines are derived: at the forced tick one mode record holds at most `pi Delta` (about 135)
electron masses (`ModeRecord.single_line_iff`), so the electron is one line and a heavier object
spans at least `ceil(m/(pi Delta))` lines (KA `LineCount.electron_unit_line_count`; muon 2, nucleon
14 as in Hadrons `NucleonInterface`, tau 26). The electron's record is done (FC
`RowRecord.electron_record_six_pillars`: its row as light mass, one line, six pillars at the physical
tick). The muon is a composite of five
coordinate lines whose binding fits their slack, no cells of its own (FC `RowRecord.muonComposite`,
`muon_binding_holds`). Open there: line additivity (KA `LineCount`, `hadd`); the muon's binding Protocol;
the row credits `-chi - pi chi` read as Reversible Encoding terms; the tau (26 lines at least: the
muon's lines plus two `Delta^2` coordinates of fourteen lines each). The principal branch `pi` (Capacity's budget, Map's
tolerance) is derived from the flag readout (`ModeRecord.principal_range`); Map's drift and gain
bound and Margin's cell are derived. Next: a composite instance with a real overhead, labels and
transfer law (a hadron cone; capacity step done, Hadrons `NucleonInterface`).

Local pillar predicates that are not yet instances of `PersistenceMechanics.PillarNecessity`
(each defines its own `Capacity`, `Margin`, `Toll`, `Governor`): EP `ProgramWitness` (ring
programs), KA `SectorPillars` (supplied `Hypotheses` per candidate), Decay `SectorStability`
(objects and decay relations). They are screens, not competing definitions: KA's states its bridge
to the generic model (`SectorPillars.RealizesGeneric`, `sector_necessary`). All three wait on the
same missing map: catalogue entry to its record (FC `RowRecord`: line count `lines`, light mass from
the row; done for the electron; records above `pi Delta` as `CompositeExecution`s of lines). With that map each screen's
supplied hypotheses become theorems of the entry's record, or the screen is retired.
