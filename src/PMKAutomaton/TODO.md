# PMKAutomaton — open work

## Roadmap: the contract EP consumes

Work proceeds from the bottom up. Supply an autonomous rule and certified
recurring localized patterns. EP owns particle identification and comparison.
Mass is reversals per period (`OccupancyCost`); restoration belongs to decay.
Use [SCOPE](../../SCOPE.md#named-premises) for named inputs.

- **K1 — Native carrier-event clock.** Admit complete E8 events and receiver actions from the 32 sector projections; reconcile stream sides with class-preserving reversal and specify a transforming retained order or a justified symmetry restriction (`CarrierSlotGeometry.no_integral_direction`, `reversal_does_not_exchange_classes`, `SerialCarrierSchedule.no_fixed_equivariant_frame`).
- **K2 — Native collision rule.** Derive same-carrier routing after event/port admission; serial polling separates different carriers but leaves pass/exchange on one carrier (`SerialCarrierSchedule.shared_activation_iff`, `active_collision_choice`; `RootCollisionRoutes.mutual_not_reversible`).
- **K3 — Energy readout.** Define and prove a native conserved account and its physical normalization. Larger-radius and nonlocal accounts are allowed. Blockers: `LocalMassObstruction.no_joint_at_rest_normalization`; `JointInvariants.additive_account_uniform` leaves infinitely many uniform-normalized accounts.
- **K4 — Aligned 1+1 lift.** Lift the admitted rule to the aligned root region with native spatial motion, localization and return. Blockers: EP `SpacetimeProgram.execution_changes_space` forbids treating a fixed spatial line as the full root execution; `CollisionBoundary.no_confined_collision_only` excludes the tested collision-only binding rule.
- **K5 — Certified census interface.** Export admitted states, rule, invariant sectors, return period, reversals, drift/support and perturbation certificates. Blockers: `AutonomousRing.packet_periodic` proves recurrence, not a complete census; `MarkerRateRobust` alone proves no physical identity or self-correction.

## Autonomous-rule certificates

- Derive the physical retained slot order and its symmetry action; no fixed serial word has full clock-group equivariance (`SerialCarrierSchedule.invariant_frames_empty`; [SCOPE](../../SCOPE.md#named-premises)).
- Derive a native implementation of the two-event guard or label-slot coupling with strict idle identity and admitted complete E8 events (`ScheduleGates.own_idle_not_identity`, `CarrierSlotGeometry.no_integral_direction`).

- Classify mixed stored-clock/packet radius-one/two densities without replacing the full kernel by the pure-clock family (`JointInvariants`, `ClockDensityBasis`).
- Classify labelled pass/exchange invariant kernels, including the supplied Cartesian test alphabet (`RootCollisionRoutes.fullRule`).
- Certify scattering with the incoming background's joint invariants; inserted clock changes cross sectors (`JointInvariants.single_phase_change_not_preserving`).
- Identify the retained reading and symmetry action before applying Closure to a nonconstant gate (`ClockPhaseSymmetry.full_root_invariance_constant`, `ClockSymmetry.swap_changes_clockReading`).
- Classify the full inverse-paired phase tables beyond the kind-1/kind-4 gate subclass (`PhaseTimedRing.InversePaired`).
- Prove general gate-cycle/primitive-period formulas beyond the singleton certificate (`ClockGatedCycle.unit_cycle`; `tools/phase_gate_census.cpp`).
- Prove the general static-reflector gap and minimality classification (`AutonomousRing.mirror43_not_robust`).
- Classify kind-2/3 primitive periods and winding at 43 sites (`AutonomousRing.closed_half_rate_two`, `closed_half_rate_three`).
- Derive physical localization, retained labels and native Margin for the admitted E8 model; distinguish reflection from inverse-time conjugacy (`AutonomousRing.Admissible`, `reflect_tick`).
- Derive or calibrate the shared tick duration before exporting physical-time comparisons (`PMSubstrate.ClockScale.TickDuration`).
- Classify interacting families after native collision/spatial admission (`CollisionBoundary.no_confined_collision_only`).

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
