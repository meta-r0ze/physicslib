# PMKAutomaton — open work

See the [named premises](../../SCOPE.md#named-premises) and the [checked results](OVERVIEW.md).

## Timed and interacting persistent targets

- Classify all mixed stored-clock/packet radius-one and radius-two densities; the pure-clock family and on-site basis are not the full kernel (`JointInvariants`, `ClockDensityBasis`).
- Classify labelled pass/exchange kernels, including the supplied `Root × Channels` test; separately derive physical root/channel admission (`RootCollisionRoutes.fullRule`, EP `RootCollisionCharge`).
- State the physical energy readout and admitted normalization family; uniform number-normalization is underdetermined, while all-at-rest local normalization fails (`ClockMassObstruction.no_joint_at_rest_normalization`).
- Derive the stored site-clock encoding from an admitted E8 background or replace it with a successful geometric rule; the two affine trials cannot rest (`SiteClockReading`, `GeometricClockTrial.no_at_rest_return`).
- Classify scattering of incoming localized background differences with their joint invariant values; inserting a phase change crosses sectors (`JointInvariants.single_phase_change_not_preserving`).
- Identify the retained clock-plane reference under symmetries before using nonconstant gates; full-root scalar invariance forces constancy (`ClockPhaseSymmetry.full_root_invariance_constant`).
- Identify a clock-error-robust labelled charged recurring at-rest pattern with physical Margin; invariant-sector rate robustness does not prove physical identity (`JointInvariants.recurring_when_agreement_preserved`).
- Lift an admitted per-site clock reading/localized difference from the vacuum rule to the aligned 1+1 root region before a proton census (`SiteClockPacket.realizes_tick`, EP `SpacetimeProgram`).
- Classify the full inverse-paired phase-table space; the complete gate census covers only kinds 1/4 (`PhaseTimedRing.InversePaired`).
- Admit root-pair/channel-label/outgoing-stream data and a physical collision cost; the two fixed-payload routings are not the full successor family (`RootCollisionRoutes.full_erases_native`, `mutual_not_reversible`).
- Classify marker-mediated interacting families after routing is specified; collision-only free streams cannot bind (`CollisionBoundary.no_confined_collision_only`).
- Prove the general gate-subclass cycle and minimal-period formulas beyond the singleton n=43 certificate (`tools/phase_gate_census.cpp`).

## Autonomous excitation cycles

- Prove the general static-reflector gap classification, minimality and marker-robustness failure, beyond the concrete 43-site witness (`AutonomousRing.mirror43_not_robust`).
- Classify primitive periods and lifted winding of kinds 2/3 at n=43; the all-n mean 43/2 is proved (`closed_half_rate_two/three`).
- Turn the finite script cycle covers into kernel certificates if they enter a later physical theorem (`tools/autonomous_ring_census.py`).
- Prove substrate localization, retained physical identity and an admitted native Margin for any proposed family; scalar-rate robustness is not self-correction (`RestingAtRate`, `MarkerRateRobust`).
- Derive or calibrate the shared physical tick duration; no theorem selects kappa (`PMSubstrate.ClockScale.TickDuration`; [SCOPE](../../SCOPE.md#named-premises)).
- Identify the Boolean model with a labelled E8 excitation and stationary vacuum, and derive its physical successor (`AutonomousRing.Admissible`).
- Distinguish kinematic clock-line reflection from inverse-time conjugacy (`AutonomousRing.reflect_tick`).

## Reachable occupied background

This joint-successor work is parked for decay and reference renewal. Mass counts held
events; it does not count consumption or erasure. Closed-ring erasure is zero
(`BoundaryErasure.cycleErased`).

- Identify the physical background/packet partition and its gross consumption, restoration and conserved-resource account; distinguish restored use from net background debit (`JointSuccessorConstraints.net_debit_independent`).
- Define locality and primitive-root-event admission for arbitrary joint successors before forming the constraint set A (`RecordTransport.tick_local`, `ClockedRootTrials.quiet_trial_tick`).
- Specify joint charge/label readouts, the joint symmetry action, the physical no-packet embedding and the clamped-background restriction (`Components.joint_lift_iff`, `ClockSymmetry.Gplus`).

- Construct the admitted vacuum/reference ⊗ one-packet successor and derive its controller requests and packet-bank operation from the reachable state (`ClockedRootTrials.historyCount`, `Components.jointTick`).
- Identify every executed record write, export and reset, its owner, and the restoring mode or input port; derive the ready supply instead of assuming a loaded train (`RecordSupply.clean_supply`, `OddReferenceSource.odd_seed_train_restores`).
- Prove restoration within the same 43-tick period with no intermediate resource deficit, and return the background/reference inventory to the certified stationary family (`BoundaryErasure.cycleErased`, `OddReferenceSource.rest_stationary`).

## Admission and ports

- Bind the retained requests, port arrivals and branch pulses in one admitted successor (`Components.jointTick`).
- Identify the occupied comparator and the live or record port that the consumer reads (`RingReceiver.receiver_flag_eq`).
- Admit the link and derive its through law conditional on the retained history (`Interface.Handoff.principal_through_area_eq`).

## Clock and accounting

- Identify the clock data retained by physical execution before imposing the full root-stabilizer invariance (`ClockSymmetry.swap_changes_clockReading`).

- Calibrate the root pulse on the substrate tick and select its principal branch (`RootClockCalibration.phase_alias_iff`).
- Specify allowed pulse overlaps and common-clock capacity for the admitted word (`Values.shortSerialTicks`).
- Supply detector support, booked visits and their price in common units (`LocalController.traceExchangeFlagCost`).
- Supply export ownership, disposal and the return connection (`BoundaryErasure.policy_cycle_counts_booked_exports`).
- Identify shared jobs by state, time and resource, and resolve contention (`RefreshSchedule.minimal_is_ledger`).

## Reference supply

- Identify the occupied incoming reference and its renewal at each accepted visit (`OddReferenceSource.odd_seed_train_restores`).
- Derive the accepted disturbance and tolerance for that supplied orbit (`OpenHandoff.acceptance_iff_supply`).
