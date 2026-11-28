# PMElementaryParticles — open work

EP consumes the [PMKAutomaton roadmap K1--K5](../PMKAutomaton/TODO.md#roadmap-the-contract-ep-consumes).
Machine-rule construction belongs there. [SCOPE](../../SCOPE.md#named-premises)
records the inputs. The retired ledger-derivation program has no open tasks.

## Identification

- Define physical generation, electric-charge, colour-multiplet and B/L sectors on the native amplitude space; instantiate their conserved payload operators (`WallExchange.payload_symmetry_iff`, `CarrierChannels`, `FootprintNoGo`).
- Identify the photon sector and its transverse modes in the aligned-root amplitude walk (`VacuumSplit.vacuum_preserved`; roadmap K4/K5).
- Derive sector inputs p, delta and Y before computing charged-lepton rest energies (`NativeFlavourWall.native_observed`, `RestPhaseBridge.arbitrarily_small_positive_gap`).
- Match the centered classical turn-cost limit to vacuum-relative sector energy and fix the reference unit by definition after a positive sector is identified (`RestPhaseBridge.tick_generator_split`, `frame_kac_error`, `unit_normalization`).
- Identify colour-composite sectors through their interacting spectrum, not isolated quark or node-ring footprints (`ConfinedWalk.cube_axisStep_unitary`; roadmap K2/K5).
- Transport the generation-root constraints to the amplitude operator without treating tier lists or generation labels as spectral inputs (`FootprintNoGo`, `FullGenerationOrbits`, `TierLedger.tiersFor`).

## Comparison

- Compare conserved-sector rest spectra and classical cost limits with data after identity and a common energy/time unit are fixed (`RestPhaseBridge.frame_kac_error`, `PMSubstrate.ClockScale.TickDuration`).
- State which declared lepton/quark comparison entries, scales and residuals are tested by a native output (`LeptonMasses`, `QuarkMasses`, `SpeciesFootprints`).
- Instantiate physical time comparisons from the shared tick-duration input without adding a second clock calibration (`PhysicalUnits.rootTickSeconds`, `PMSubstrate.ClockScale.TickDuration`).

## Decay

- Bind physical external states and the carrier current to the machine's admitted decay execution (`ExternalStates`, `NativeExternal`, `CarrierTransitionOperator.substrateOperator`; upstream `JointSuccessorConstraints`).
- Relate certified recurring-pattern transitions and boundary records to physical partial rates (`ProtocolDynamics`, `RateModel`, `BoundaryErasure.cycleErased`).
- Assemble the second-stage radiative kernel and derive the supplied correction coefficients/running law (`MuonQEDLoops`).
- Derive the inclusive hadronic factor for the branch comparison (`TauBranching.branching`).
