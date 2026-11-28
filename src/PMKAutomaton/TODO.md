# PMKAutomaton — open work

## Roadmap: the contract EP consumes

PMAction supplies the amplitude dynamics. EP uses conserved-sector spectra
for particle identification and comparison. The receiver ring remains a
node-processing, registration and decay model. Its clock-gate census is not
the substrate-particle construction. See [PMAction](../PMAction/OVERVIEW.md#amplitude-walk-and-the-rest-phase-bridge)
and [SCOPE](../../SCOPE.md#named-premises).

- **K1 — Amplitude turning.** Match the existing time-independent unitary factors to the aligned-root walk. No receiver request clock is needed for `LocalUnitary.rotation`; the root/stencil match is open (`WilsonSplit.generator_identity`, `ClockTickWeights.forward_one_orbit`).
- **K2 — Interaction vertex.** Connect the PMAction weak vertex and couplings to admitted multi-carrier states and prove joint conserved charges (`WeakVertex.vertex_eq`, `ChargedCurrent.vertex_coefficient`, `NativeFlavourWall.native_payload_symmetry`).
- **K3 — Sector energy and cost.** Match the finite split spectrum, exact Hamiltonian and physical energy reference; instantiate the classical occupancy bridge without replacing it by Born flip probabilities (`RestPhaseBridge.exact_energy_conserved`, `tick_generator_split`, `frame_kac_error`, `TwoStreamDispersion.born_ratio_zero`).
- **K4 — Aligned-root walk.** Identify the six forward/six backward/twelve silent root contributions and their Closure weights with an operator on the aligned region (`ClockAlignment.clockAxisRoots_counts`, `ClockTickWeights.forward_one_orbit`, `SplitUpdate.update_local`).
- **K5 — Sector spectra.** Define physical sectors on the amplitude state space, prove their generator invariance and obtain their lowest rest energies from derived inputs (`WallExchange.payload_symmetry_iff`, `WallDispersion.two_dirac_particles`, `RestPhaseBridge.arbitrarily_small_positive_gap`).

## Node processing and registration

- Match node receiver fields and requests to an amplitude readout, with its measurement or retained-record contract (`RingReceiver.tick`, `Measurement.born`, `CoherentComparisonRepair.uncompute`).
- Prove physical node registration and tolerance for the admitted readout, without using a receiver census as a particle spectrum (`ReversalEvents.registrations_eq_reversals`, `AutonomousRing.MarkerRateRobust`).
- Specify any native retained slot order and its transformation if the serial interface is used (`SerialCarrierSchedule.no_fixed_equivariant_frame`).

## Decay

`JointSuccessorConstraints` belongs here. Its one-way model does not select an
occupied-background successor. These are renewal and decay obligations, not
conditions imposed before reading mass from a recurring native pattern.

- Identify the physical background/packet split and gross consumption/restoration account (`JointSuccessorConstraints.net_debit_independent`).
- Define locality and primitive root-event admission for arbitrary joint successors (`RecordTransport.tick_local`, `ClockedRootTrials.quiet_trial_tick`).
- Specify joint charge/label readouts, symmetry, no-packet embedding and clamped-background restriction (`Components.joint_lift_iff`).
- Construct the admitted occupied successor and derive its requests and bank operation (`Components.jointTick`).
- Identify each write/export/reset, its owner, source and readiness deadline (`RecordSupply.clean_supply`).
- Prove within-period renewal and stationary-background return without an intermediate deficit (`OddReferenceSource.rest_stationary`, `BoundaryErasure.cycleErased`).
- Identify export ownership, disposal and return connections (`BoundaryErasure.policy_cycle_counts_booked_exports`).
- Derive the occupied reference and loaded seed at each accepted renewal visit (`OddReferenceSource.odd_seed_train_restores`).
- Derive accepted disturbances and tolerance for that occupied orbit (`OpenHandoff.acceptance_iff_supply`).
