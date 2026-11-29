# PMElementaryParticles — open work

EP uses the [PMAction amplitude tasks](../PMAction/TODO.md#amplitude-spectrum-links)
and the [node-machine roadmap](../PMKAutomaton/TODO.md#node-machine-roadmap).
[SCOPE](../../SCOPE.md#named-premises) owns the physical inputs.

## Identification

- Identify physical charge, generation, colour and B/L sectors on the selected amplitude space and apply upstream conservation (`GeneratorConstraintBoundary`, `AlignedAmplitude.stencil_preserves_generation`, `WallExchange.payload_symmetry_iff`).
- Identify the retained reference family and energy basis once the native generator and required workload are derived (`TrialityWalk.reference_ray_fixes_generations`; PMAction `GeneratorSelection`).
- Reconcile the raw clock exchange with the flavour reference under omitted-class transport before assigning flavour names (`TrialityWalk.clock_exchange_transport`, `reference_exchange_transport`; PMFlavor `ReferenceFlavour.reference_z2_balance`).
- Identify the photon sector and transverse modes of the assembled walk (`VacuumSplit.vacuum_preserved`, `ConcreteFermion.kernel_coordinates`).
- Identify charged-lepton lowest rest-phase states from the derived sector spectra, not the declared tiers (`TrialityWalk.beta_odd_readout`, `link_odd_readout`; PMAction `GeneratorSelection`).
- Identify colour-composite sectors through their interacting spectra; isolated quark ledgers are not persistence certificates (`ConfinedWalk.cube_axisStep_unitary`, `RootCollisionCharge`).
- Transport the classical turn/phase limit to the vacuum-relative sector reading and define the common reference unit (`RestPhaseBridge.frame_kac_error`, `unit_normalization`).

## Comparison

- Compare identified sector spectra with data after a common energy/time unit is fixed (`RestPhaseBridge.frame_kac_error`, `PMSubstrate.ClockScale.TickDuration`).
- Determine which declared comparison targets are native outputs; arithmetic line coverage alone constructs no particle (`LineCapacity.lines_minimal`, `SpeciesFootprints`).
- Instantiate physical time comparisons from the shared tick-duration input (`PhysicalUnits.rootTickSeconds`, `PMSubstrate.ClockScale.TickDuration`).

## Decay

- Bind physical external states and the carrier current to the admitted node decay execution (`ExternalStates`, `NativeExternal`, `CarrierTransitionOperator.substrateOperator`; upstream `JointSuccessorConstraints`).
- Relate state transitions and boundary records to physical partial rates (`ProtocolDynamics`, `RateModel`, `BoundaryErasure.cycleErased`).
- Assemble the second-stage radiative kernel and derive supplied correction coefficients and running law (`MuonQEDLoops`).
- Derive the inclusive hadronic factor for the branch comparison (`TauBranching.branching`).
