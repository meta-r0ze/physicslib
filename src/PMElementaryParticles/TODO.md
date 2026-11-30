# PMElementaryParticles — open work

EP uses the [PMAction amplitude tasks](../PMAction/TODO.md#amplitude-spectrum-links)
and the [node-machine roadmap](../PMKAutomaton/TODO.md#node-machine-roadmap).
[SCOPE](../../SCOPE.md#named-premises) owns the physical inputs.

## Identification

- Derive which common-input hypothesis fails for physical generations: seeds/rates, on-site coin, admitted domain or reference restriction; the existing geometric distinctions force none (`SpinRootFamily.full_family`, `TrialityWalk.reference_ray_fixes_generations`, `AlignedRootWalk.homogeneous_sector_charpoly`; PMAction TODO).
- Identify physical colour and B/L observables on the selected amplitude space; generation and free-payload charge transport are certified on their stated common domains (`AlignedRootWalk.walk_preserves_generation`, `WalkCharge.free_links`).
- Identify the retained reference family and energy basis once the native generator and required workload are derived (`TrialityWalk.reference_ray_fixes_generations`; PMAction `GeneratorSelection`).
- Reconcile the raw clock exchange with the flavour reference under omitted-class transport before assigning flavour names (`TrialityWalk.clock_exchange_transport`, `reference_exchange_transport`; PMFlavor `ReferenceFlavour.reference_z2_balance`).
- Identify the photon sector and transverse modes of the assembled walk (`VacuumSplit.vacuum_preserved`, `ConcreteFermion.kernel_coordinates`).
- Identify charged-lepton lowest rest-phase states from the derived sector spectra, not the declared tiers (`TrialityWalk.beta_odd_readout`, `link_odd_readout`; PMAction `GeneratorSelection`).
- Identify colour-composite sectors through their interacting spectra; isolated quark ledgers are not persistence certificates (`ConfinedWalk.cube_axisStep_unitary`, `RootCollisionCharge`).
- Select the vacuum and excitation eigenmodes, then remove the free angle/half-gap mismatch before defining the reference unit (`AlignedRestPhase.relative_eigenphase`, `half_gap_error`, `half_gap_match`).

## Comparison

- Compare identified sector spectra with data after a common energy/time unit is fixed (`RestPhaseBridge.frame_kac_error`, `PMSubstrate.ClockScale.TickDuration`).
- Determine which declared comparison targets are native outputs; arithmetic line coverage alone constructs no particle (`LineCapacity.lines_minimal`, `SpeciesFootprints`).
- Instantiate physical time comparisons from the shared tick-duration input (`PhysicalUnits.rootTickSeconds`, `PMSubstrate.ClockScale.TickDuration`).

## Decay

- Bind physical external states and the carrier current to the admitted node decay execution (`ExternalStates`, `NativeExternal`, `CarrierTransitionOperator.substrateOperator`; upstream `JointSuccessorConstraints`).
- Relate state transitions and boundary records to physical partial rates (`ProtocolDynamics`, `RateModel`, `BoundaryErasure.cycleErased`).
- Assemble the second-stage radiative kernel and derive supplied correction coefficients and running law (`MuonQEDLoops`).
- Derive the inclusive hadronic factor for the branch comparison (`TauBranching.branching`).
