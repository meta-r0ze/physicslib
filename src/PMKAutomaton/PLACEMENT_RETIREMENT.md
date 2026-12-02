# Internal-axis Dirac placement retirement

The canonical placement is `PMKAutomaton.TypedModes`: spacetime Sites (spin and
wall), internal carrier (type and charge), and generation key are separate factors.
The internal-coordinate Dirac realization is deleted, not archived. Carrier parity,
reflection words and register circuits remain coordinate certificates. Word length
is neither a minimum price nor a physical event rate.

## Migrations and retained results

- `TypedModes` keeps its factor construction and charge intertwiners; the two obsolete-placement conflict witnesses are removed. `ColourRegister.colour_not_on_axes` retains the general obstruction.
- `TrialityWalk` replaces the internal-coordinate spin/Wilson operators by `typedWilson` and `typedLinks`, using `TypedModes.onSites`; its class-support theorems are restated on typed modes. `GenerationIndexBridge.typed_class_support` consumes them. All class/key tables remain.
- `IsolatedExcitation` uses typed occupied-bank labels. `BetaCalibration` uses the normalized trace of the typed identity, with 192 basis labels per class chart, and preserves its supplied equal-channel ledger values. No rate or price follows from that trace.
- `ClassAdmission` and `GenerationVacuumChoice` use a supplied direct sum of common spacetime generators, with no internal-coordinate embedding. Their admission/symmetry conclusions remain conditional on that abstract model.
- `CarrierRegisterChirality` retains abstract spin-by-packet masks. `RegisterInteraction`, `LocalIsometricDynamics`, `StateIdentification` and `EvenComplement` keep their generic algebra, isometries, observation, clock and uniform-vector results; specialized placement wrappers are removed.
- `NativeFlavourCurrent`, `NativeMassBasis`, `NativeReferenceFreedom`, `NativeFlavourPropagation`, `LightFlavourPreparation`, `LabelOrderComparison` and `WeakCurrentBridge` retain abstract wall matrices, diagonalization, reference eigenstates and preparation. Encoded internal-axis evolution/current/mass-frame wrappers are removed. Generic transport remains in `IsometricDynamics` and `FlavourEvolution`.
- `OddReferenceSource` retains internal record seeds, root-word loading and renewal. Its physical rest-mode wrappers are removed; `coordinate_stationary`, `load_record_coordinate` and `record_modes_distinct` make the remaining coordinate statements explicit. `SectorDisturbance.odd_loader_changes` uses these record statements.
- `NoGo.no_rest_phase_reader` is restated for any constant vector; its exponential/kernel lemma remains. The obsolete physical rest field and split-update examples are removed.
- `VectorEvenFrame` retains even internal geometry and uses independent bank tags (`bankState`, `bank_even`); its obsolete Hamiltonian stationarity wrapper is removed.
- `NativeLocalityBoundary.second_block` is generalized to arbitrary finite indices; the specialized old-placement nonlocality example is removed. `AlignedAmplitude` drops its old-placement intertwiner; its root geometry and stencil facts remain. `LinkCrossing` drops an unused retired import.
- `SplitClassBlindFlip` uses the original `CarrierWeyl` permutation/intertwiner directly as an internal coordinate circuit. `NativeDetuning` and `ColourWallCrossing` rename coordinate-swap diagnostics to prevent a spacetime-beta reading. No certificate is promoted to a price.
- `ElectricChiralKick` keeps abstract masks, kick/bank algebra and conditional flag/toll accounts, while deleting the internal-axis current/pulse implementation. `WalkCharge` retains abstract charge and wall-exchange constraints.
- `Interface` exports the generic register interaction and coordinate-only loader results instead of obsolete physical current/rest wrappers. Machine and library roots drop deleted imports. Components and paper maps now name the separate factors and supplied observation/admission contracts.

## Deleted source modules

- `PMAction.NativeFlavourWall`
- `PMConstants.CarrierRegisterModel`
- `PMConstants.CarrierRegisterVacuum`
- `PMFlavor.NativeFlavourStationarity`
- `PMKAutomaton.Machine.CarrierClassBundle`
- `PMKAutomaton.Machine.CarrierClifford`
- `PMKAutomaton.Machine.CarrierReadoutQuotient`
- `PMKAutomaton.Machine.CarrierVacuumEvolution`
- `PMKAutomaton.Machine.CarrierVacuumSector`
- `PMKAutomaton.Machine.RegisterReference`
- `PMKAutomaton.Machine.RegisterSplit`
- `PMKAutomaton.Machine.RegisterVacuum`

## Removed declarations

This exhaustive API list includes private helpers. Names are grouped by former source file; no retired implementation is kept.

### `src/PMAction/ColourRegister.lean`

`.acts`

### `src/PMAction/EvenComplement.lean`

`PMAction.EvenComplement.backH_uniform`, `PMAction.EvenComplement.back_uniform`, `PMAction.EvenComplement.beta_uniform`, `PMAction.EvenComplement.gamma_uniform`, `PMAction.EvenComplement.hop_uniform`, `PMAction.EvenComplement.one_way`, `PMAction.EvenComplement.raw_not_hermitian`

### `src/PMAction/LocalIsometricDynamics.lean`

`PMAction.CarrierLocalCompletion.coin_supported`, `PMAction.CarrierLocalCompletion.dependency_card`, `PMAction.CarrierLocalCompletion.direction_supported`, `PMAction.CarrierLocalCompletion.even_fixed`, `PMAction.CarrierLocalCompletion.factorization`, `PMAction.CarrierLocalCompletion.label_count`, `PMAction.CarrierLocalCompletion.population`, `PMAction.CarrierLocalCompletion.reach_refl`, `PMAction.CarrierLocalCompletion.readout_ticks`, `PMAction.CarrierLocalCompletion.torus_readout`, `PMAction.CarrierLocalCompletion.update`, `PMAction.CarrierLocalCompletion.update_local`, `PMAction.CarrierLocalCompletion.update_supported`, `PMAction.CarrierLocalCompletion.update_unitary`

### `src/PMAction/NativeDetuning.lean`

`PMAction.NativeDetuning.beta_crossings`, `PMAction.NativeDetuning.beta_swaps_axes`, `PMAction.NativeDetuning.colour_crosses_iff`, `PMAction.NativeDetuning.lepton_always_crosses`

### `src/PMAction/NativeFlavourWall.lean`

`PMAction.NativeFlavourWall.Config`, `PMAction.NativeFlavourWall.Labels`, `PMAction.NativeFlavourWall.Modes`, `PMAction.NativeFlavourWall.coordinate`, `PMAction.NativeFlavourWall.coordinate_isometry`, `PMAction.NativeFlavourWall.embedding`, `PMAction.NativeFlavourWall.encode`, `PMAction.NativeFlavourWall.encode_ne_zero`, `PMAction.NativeFlavourWall.encoded_eigenstate`, `PMAction.NativeFlavourWall.evolution_readout`, `PMAction.NativeFlavourWall.evolution_unitary`, `PMAction.NativeFlavourWall.generator`, `PMAction.NativeFlavourWall.isometry`, `PMAction.NativeFlavourWall.light_state_realized`, `PMAction.NativeFlavourWall.momentum`, `PMAction.NativeFlavourWall.nativeHamiltonian`, `PMAction.NativeFlavourWall.nativeHamiltonian2`, `PMAction.NativeFlavourWall.nativeHamiltonian2_equal`, `PMAction.NativeFlavourWall.native_encoded_eigen_iff`, `PMAction.NativeFlavourWall.native_energy_iff`, `PMAction.NativeFlavourWall.native_hermitian`, `PMAction.NativeFlavourWall.native_observed`, `PMAction.NativeFlavourWall.native_observed2`, `PMAction.NativeFlavourWall.native_payload_symmetry`, `PMAction.NativeFlavourWall.observed`, `PMAction.NativeFlavourWall.register_count`

### `src/PMAction/StateIdentification.lean`

`PMAction.Clock.factors`, `PMAction.Clock.native_ticks`, `PMAction.Clock.tick_eq`, `PMAction.NativeSector.alpha_obs`, `PMAction.NativeSector.beta_obs`, `PMAction.NativeSector.branch_realized`, `PMAction.NativeSector.diag`, `PMAction.NativeSector.diag_hermitian`, `PMAction.NativeSector.diag_obs`, `PMAction.NativeSector.gamma_obs`, `PMAction.NativeSector.hopN`, `PMAction.NativeSector.hop_adjoint`, `PMAction.NativeSector.hop_obs`, `PMAction.NativeSector.nativeHamiltonian`, `PMAction.NativeSector.nativeHamiltonian_hermitian`, `PMAction.NativeSector.native_obs`, `PMAction.NativeSector.native_parity`, `PMAction.NativeSector.obs_rsmul`, `PMAction.NativeSector.observed_evolution`, `PMAction.NativeSector.odd_branches`, `PMAction.NativeSplit.L`, `PMAction.NativeSplit.Lat`, `PMAction.NativeSplit.Odd`, `PMAction.NativeSplit.beta8_obs`, `PMAction.NativeSplit.betaL`, `PMAction.NativeSplit.betaL_hermitian`, `PMAction.NativeSplit.coef`, `PMAction.NativeSplit.coefL`, `PMAction.NativeSplit.coefL_obs`, `PMAction.NativeSplit.coef_obs`, `PMAction.NativeSplit.coinN`, `PMAction.NativeSplit.coin_obs`, `PMAction.NativeSplit.directionN`, `PMAction.NativeSplit.direction_obs`, `PMAction.NativeSplit.eigen_iff`, `PMAction.NativeSplit.emb`, `PMAction.NativeSplit.emb_isometry`, `PMAction.NativeSplit.neighborN`, `PMAction.NativeSplit.neighborN_hermitian`, `PMAction.NativeSplit.neighbor_obs`, `PMAction.NativeSplit.stationary_iff`, `PMAction.NativeSplit.torus_obs`, `PMAction.NativeSplit.updateN`, `PMAction.NativeSplit.updateN_unitary`, `PMAction.NativeSplit.update_obs`

### `src/PMConstants/CarrierRegisterModel.lean`

`PMConstants.CarrierRegisterModel.Config`, `PMConstants.CarrierRegisterModel.Modes`, `PMConstants.CarrierRegisterModel.Payload`, `PMConstants.CarrierRegisterModel.SpinLabels`, `PMConstants.CarrierRegisterModel.betaObserved`, `PMConstants.CarrierRegisterModel.betaWord`, `PMConstants.CarrierRegisterModel.beta_matrix`, `PMConstants.CarrierRegisterModel.beta_payload_observed`, `PMConstants.CarrierRegisterModel.beta_word_observed`, `PMConstants.CarrierRegisterModel.coordinate`, `PMConstants.CarrierRegisterModel.coordinate_isometry`, `PMConstants.CarrierRegisterModel.embedding`, `PMConstants.CarrierRegisterModel.isometry`, `PMConstants.CarrierRegisterModel.mode_count`, `PMConstants.CarrierRegisterModel.payload_observed`, `PMConstants.CarrierRegisterModel.register_count`, `PMConstants.CarrierRegisterModel.sector_count`, `PMConstants.CarrierRegisterModel.weak_colour_separate`

### `src/PMConstants/CarrierRegisterVacuum.lean`

`PMConstants.CarrierRegisterVacuum.evolution_readout`, `PMConstants.CarrierRegisterVacuum.evolution_unitary`, `PMConstants.CarrierRegisterVacuum.generator`, `PMConstants.CarrierRegisterVacuum.hermitian`, `PMConstants.CarrierRegisterVacuum.observed`, `PMConstants.CarrierRegisterVacuum.observedGenerator`

### `src/PMConstants/ColourWallCrossing.lean`

`PMConstants.ColourWallCrossing.beta_fails_packet_colour`, `PMConstants.ColourWallCrossing.native_colour`

### `src/PMConstants/GenerationVacuumChoice.lean`

`PMConstants.GenerationVacuumChoice.same_class_vacuum`

### `src/PMElementaryParticles/ElectricChiralKick.lean`

`PMElementaryParticles.ElectricChiralKick.coordinateSwap`, `PMElementaryParticles.ElectricChiralKick.electricCurrent`, `PMElementaryParticles.ElectricChiralKick.highPulse`, `PMElementaryParticles.ElectricChiralKick.high_observed`, `PMElementaryParticles.ElectricChiralKick.high_preserves_occupation`, `PMElementaryParticles.ElectricChiralKick.high_unitary`, `PMElementaryParticles.ElectricChiralKick.lowPulse`, `PMElementaryParticles.ElectricChiralKick.low_observed`, `PMElementaryParticles.ElectricChiralKick.low_unitary`, `PMElementaryParticles.ElectricChiralKick.pair_observed`, `PMElementaryParticles.ElectricChiralKick.port_mask_swap`, `PMElementaryParticles.ElectricChiralKick.swapUpdate`, `PMElementaryParticles.ElectricChiralKick.swap_observed`, `PMElementaryParticles.ElectricChiralKick.swap_twice`

### `src/PMElementaryParticles/GenerationIndexBridge.lean`

`PMElementaryParticles.GenerationIndexBridge.native_class_support`

### `src/PMElementaryParticles/IsolatedExcitation.lean`

`PMElementaryParticles.IsolatedExcitation.distinct_stationary_modes`, `PMElementaryParticles.IsolatedExcitation.vacuumMode`, `PMElementaryParticles.IsolatedExcitation.vacuum_nonunique`, `PMElementaryParticles.IsolatedExcitation.vacuum_population`, `PMElementaryParticles.IsolatedExcitation.vacuum_stationary`

### `src/PMElementaryParticles/TrialityWalk.lean`

`PMElementaryParticles.TrialityWalk.alpha_phase_entry`, `PMElementaryParticles.TrialityWalk.alpha_real_entries`, `PMElementaryParticles.TrialityWalk.beta_entry`, `PMElementaryParticles.TrialityWalk.beta_odd_readout`, `PMElementaryParticles.TrialityWalk.link_odd_readout`, `PMElementaryParticles.TrialityWalk.nativeLinks`, `PMElementaryParticles.TrialityWalk.nativeWilson`, `PMElementaryParticles.TrialityWalk.wilson_odd_restriction`

### `src/PMElementaryParticles/WalkCharge.lean`

`PMElementaryParticles.WalkCharge.native_charge`

### `src/PMFlavor/LabelOrderComparison.lean`

`PMFlavor.LabelOrderComparison.native_step_observed`, `PMFlavor.LabelOrderComparison.native_wall_flag`, `PMFlavor.LabelOrderComparison.native_wall_loop`, `PMFlavor.LabelOrderComparison.wallStep`

### `src/PMFlavor/LightFlavourPreparation.lean`

`PMFlavor.LightFlavourPreparation.native_light_propagation_exists`

### `src/PMFlavor/NativeFlavourCurrent.lean`

`PMFlavor.NativeFlavourCurrent.arbitrary_mixing_realized`, `PMFlavor.NativeFlavourCurrent.charged_in_mass_basis`, `PMFlavor.NativeFlavourCurrent.compressed`, `PMFlavor.NativeFlavourCurrent.massFrame`, `PMFlavor.NativeFlavourCurrent.mass_frame_isometry`, `PMFlavor.NativeFlavourCurrent.nativeOperator`, `PMFlavor.NativeFlavourCurrent.nativeSpinProjector`, `PMFlavor.NativeFlavourCurrent.native_observed`, `PMFlavor.NativeFlavourCurrent.neutral_in_mass_basis`, `PMFlavor.NativeFlavourCurrent.observed`, `PMFlavor.NativeFlavourCurrent.operator`, `PMFlavor.NativeFlavourCurrent.projector_observed`

### `src/PMFlavor/NativeFlavourPropagation.lean`

`PMFlavor.NativeFlavourPropagation.compressed_evolution`, `PMFlavor.NativeFlavourPropagation.compressed_ticks`, `PMFlavor.NativeFlavourPropagation.evolution_intertwining`, `PMFlavor.NativeFlavourPropagation.evolve`, `PMFlavor.NativeFlavourPropagation.frame`, `PMFlavor.NativeFlavourPropagation.frame_intertwining`, `PMFlavor.NativeFlavourPropagation.frame_isometry`, `PMFlavor.NativeFlavourPropagation.packet`, `PMFlavor.NativeFlavourPropagation.packet_intertwining`, `PMFlavor.NativeFlavourPropagation.packet_isometry`, `PMFlavor.NativeFlavourPropagation.probability_eq`, `PMFlavor.NativeFlavourPropagation.tick_intertwining`, `PMFlavor.NativeFlavourPropagation.total_probability`

### `src/PMFlavor/NativeFlavourStationarity.lean`

`PMFlavor.NativeFlavourStationarity.diagonal_phase`, `PMFlavor.NativeFlavourStationarity.gap_lower_bound`, `PMFlavor.NativeFlavourStationarity.one_step_ray_iff`, `PMFlavor.NativeFlavourStationarity.pmns_positive`, `PMFlavor.NativeFlavourStationarity.pmns_ray_iff_constant`, `PMFlavor.NativeFlavourStationarity.pmns_zero_iff`, `PMFlavor.NativeFlavourStationarity.rayPersists`, `PMFlavor.NativeFlavourStationarity.ray_iff_diagonal`, `PMFlavor.NativeFlavourStationarity.ray_iff_single_energy`, `PMFlavor.NativeFlavourStationarity.residual`, `PMFlavor.NativeFlavourStationarity.residual_eq`, `PMFlavor.NativeFlavourStationarity.sampled_iff_of_band`, `PMFlavor.NativeFlavourStationarity.variance_identity`

### `src/PMFlavor/NativeMassBasis.lean`

`PMFlavor.NativeMassBasis.arbitrary_mixing_with_fixed_spectra`, `PMFlavor.NativeMassBasis.compressed_mass_hamiltonian`

### `src/PMFlavor/NativeReferenceFreedom.lean`

`PMFlavor.NativeReferenceFreedom.native_reference_eigenstate`

### `src/PMKAutomaton/AlignedAmplitude.lean`

`PMKAutomaton.AlignedAmplitude.native_coefficient_intertwining`

### `src/PMKAutomaton/Machine/CarrierClassBundle.lean`

`PMAction.CarrierClassBundle.Modes`, `PMAction.CarrierClassBundle.Native`, `PMAction.CarrierClassBundle.common_eigenvalue`, `PMAction.CarrierClassBundle.encoding`, `PMAction.CarrierClassBundle.evolution_readout`, `PMAction.CarrierClassBundle.generator`, `PMAction.CarrierClassBundle.generator_hermitian`, `PMAction.CarrierClassBundle.generator_observed`, `PMAction.CarrierClassBundle.isometry`, `PMAction.CarrierClassBundle.native_card`, `PMAction.CarrierClassBundle.native_observed_covariance`, `PMAction.CarrierClassBundle.observedGenerator`, `PMAction.CarrierClassBundle.observed_card`, `PMAction.CarrierClassBundle.readout_contract`, `PMAction.CarrierClassBundle.wallParity`, `PMAction.CarrierClassBundle.wallParityNative`, `PMAction.CarrierClassBundle.wallParity_observed`, `PMAction.CarrierClassBundle.wallParity_preserves_class`, `PMAction.CarrierClassBundle.wallParity_same`, `PMAction.CarrierClassBundle.wall_covariance`

### `src/PMKAutomaton/Machine/CarrierClifford.lean`

`PMAction.CarrierClifford.alpha_anticommutes`, `PMAction.CarrierClifford.alpha_beta`, `PMAction.CarrierClifford.alpha_gamma`, `PMAction.CarrierClifford.alpha_square`, `PMAction.CarrierClifford.beta_gamma`, `PMAction.CarrierClifford.beta_square`, `PMAction.CarrierClifford.gamma_square`, `PMAction.CarrierClifford.product_action`

### `src/PMKAutomaton/Machine/CarrierReadoutQuotient.lean`

`PMAction.CarrierReadoutQuotient.canonical_representative`, `PMAction.CarrierReadoutQuotient.generator`, `PMAction.CarrierReadoutQuotient.invisible_iff_even`, `PMAction.CarrierReadoutQuotient.observed_evolution`, `PMAction.CarrierReadoutQuotient.readout`, `PMAction.CarrierReadoutQuotient.same_readout_iff`

### `src/PMKAutomaton/Machine/CarrierVacuumEvolution.lean`

`PMAction.CarrierVacuumEvolution.coordinatesEquiv`, `PMAction.CarrierVacuumEvolution.even_inert`, `PMAction.CarrierVacuumEvolution.evolution`, `PMAction.CarrierVacuumEvolution.mem_oddSpace`, `PMAction.CarrierVacuumEvolution.oddSpace`, `PMAction.CarrierVacuumEvolution.odd_finrank`, `PMAction.CarrierVacuumEvolution.response`, `PMAction.CarrierVacuumEvolution.restricted_intertwining`, `PMAction.CarrierVacuumEvolution.unitary`

### `src/PMKAutomaton/Machine/CarrierVacuumSector.lean`

`PMAction.CarrierVacuumSector.Labels`, `PMAction.CarrierVacuumSector.alpha`, `PMAction.CarrierVacuumSector.alpha_intertwining`, `PMAction.CarrierVacuumSector.beta`, `PMAction.CarrierVacuumSector.beta_intertwining`, `PMAction.CarrierVacuumSector.embedding`, `PMAction.CarrierVacuumSector.full_intertwining`, `PMAction.CarrierVacuumSector.gamma`, `PMAction.CarrierVacuumSector.gamma_intertwining`, `PMAction.CarrierVacuumSector.h_intertwines`, `PMAction.CarrierVacuumSector.hamiltonian`, `PMAction.CarrierVacuumSector.hermitian`, `PMAction.CarrierVacuumSector.identification`, `PMAction.CarrierVacuumSector.isometry`, `PMAction.CarrierVacuumSector.oddProjector`, `PMAction.CarrierVacuumSector.parity`, `PMAction.CarrierVacuumSector.projector`, `PMAction.CarrierVacuumSector.range_iff_odd`, `PMAction.CarrierVacuumSector.rawHamiltonian`

### `src/PMKAutomaton/Machine/ChiralRegisterCurrent.lean`

`PMAction.ChiralRegisterCurrent.native_readout_on_zero`, `PMAction.ChiralRegisterCurrent.native_reference_action`

### `src/PMKAutomaton/Machine/NativeLocalityBoundary.lean`

`PMAction.NativeLocalityBoundary.C`, `PMAction.NativeLocalityBoundary.L`, `PMAction.NativeLocalityBoundary.arbitrarily_small_second_hop`, `PMAction.NativeLocalityBoundary.coefficientL_uniform`, `PMAction.NativeLocalityBoundary.coefficient_not_nilpotent`, `PMAction.NativeLocalityBoundary.coefficient_square_uniform`, `PMAction.NativeLocalityBoundary.coefficient_uniform`, `PMAction.NativeLocalityBoundary.native_neighbor_not_involution`, `PMAction.NativeLocalityBoundary.perm_uniform`, `PMAction.NativeLocalityBoundary.uniform`, `PMAction.NativeLocalityBoundary.uniformL`

### `src/PMKAutomaton/Machine/RegisterInteraction.lean`

`PMAction.RegisterInteraction.current`, `PMAction.RegisterInteraction.current_observed`, `PMAction.RegisterInteraction.current_unitary`

### `src/PMKAutomaton/Machine/RegisterReference.lean`

`PMAction.RegisterReference.Config`, `PMAction.RegisterReference.Modes`, `PMAction.RegisterReference.charge`, `PMAction.RegisterReference.chargeReadout`, `PMAction.RegisterReference.charge_observed`, `PMAction.RegisterReference.charge_unitary`, `PMAction.RegisterReference.evolution_route_readout`, `PMAction.RegisterReference.readout_commutes`, `PMAction.RegisterReference.register_count`, `PMAction.RegisterReference.route`, `PMAction.RegisterReference.routeReadout`, `PMAction.RegisterReference.route_observed`, `PMAction.RegisterReference.route_unitary`

### `src/PMKAutomaton/Machine/RegisterSplit.lean`

`PMAction.RegisterSplit.Config`, `PMAction.RegisterSplit.Modes`, `PMAction.RegisterSplit.Native`, `PMAction.RegisterSplit.clock_phase_readout`, `PMAction.RegisterSplit.clock_ticks`, `PMAction.RegisterSplit.clock_unitary`, `PMAction.RegisterSplit.coin`, `PMAction.RegisterSplit.coin_observed`, `PMAction.RegisterSplit.direction`, `PMAction.RegisterSplit.direction_observed`, `PMAction.RegisterSplit.embedding`, `PMAction.RegisterSplit.factor_observed`, `PMAction.RegisterSplit.factor_unitary`, `PMAction.RegisterSplit.factors`, `PMAction.RegisterSplit.history_readout`, `PMAction.RegisterSplit.isometry`, `PMAction.RegisterSplit.observedFactors`, `PMAction.RegisterSplit.observedUpdate`, `PMAction.RegisterSplit.one_tensor_hermitian`, `PMAction.RegisterSplit.pulse`, `PMAction.RegisterSplit.pulse_observed`, `PMAction.RegisterSplit.pulse_unitary`, `PMAction.RegisterSplit.update`, `PMAction.RegisterSplit.update_observed`, `PMAction.RegisterSplit.update_unitary`

### `src/PMKAutomaton/Machine/RegisterVacuum.lean`

`PMAction.RegisterVacuum.Config`, `PMAction.RegisterVacuum.Labels`, `PMAction.RegisterVacuum.Modes`, `PMAction.RegisterVacuum.chirality_hermitian`, `PMAction.RegisterVacuum.coordinate`, `PMAction.RegisterVacuum.embedding`, `PMAction.RegisterVacuum.evolution_readout`, `PMAction.RegisterVacuum.evolution_unitary`, `PMAction.RegisterVacuum.generator`, `PMAction.RegisterVacuum.hermitian`, `PMAction.RegisterVacuum.isometry`, `PMAction.RegisterVacuum.nativeChirality`, `PMAction.RegisterVacuum.nativeProjector`, `PMAction.RegisterVacuum.native_projector_observed`, `PMAction.RegisterVacuum.observed`, `PMAction.RegisterVacuum.observedGenerator`, `PMAction.RegisterVacuum.payload_permutation_observed`, `PMAction.RegisterVacuum.projector_hermitian`

### `src/PMKAutomaton/Machine/VectorEvenFrame.lean`

`PMAction.VectorEvenFrame.wallState`, `PMAction.VectorEvenFrame.wall_even`, `PMAction.VectorEvenFrame.wall_stationary`

### `src/PMKAutomaton/NoGo.lean`

`PMKAutomaton.NoGo.StationaryReference.restField`, `PMKAutomaton.NoGo.StationaryReference.restField_at`, `PMKAutomaton.NoGo.StationaryReference.rest_evolution_fixed`, `PMKAutomaton.NoGo.StationaryReference.split_rest_fixed`

### `src/PMKAutomaton/OddReferenceSource.lean`

`PMKAutomaton.OddReferenceSource.load_rest_coordinate`, `PMKAutomaton.OddReferenceSource.load_rest_mode`, `PMKAutomaton.OddReferenceSource.loading_pulse_stays_at_rest`, `PMKAutomaton.OddReferenceSource.restMode`, `PMKAutomaton.OddReferenceSource.rest_kernel`, `PMKAutomaton.OddReferenceSource.rest_mode_blocks`, `PMKAutomaton.OddReferenceSource.rest_modes_distinct`, `PMKAutomaton.OddReferenceSource.rest_population`, `PMKAutomaton.OddReferenceSource.rest_stationary`, `PMKAutomaton.OddReferenceSource.wallLoader`, `PMKAutomaton.OddReferenceSource.wall_loader_blocks`, `PMKAutomaton.OddReferenceSource.wall_loader_involutive`, `PMKAutomaton.OddReferenceSource.wall_loader_unitary`

### `src/PMKAutomaton/SectorCharge.lean`

`PMKAutomaton.SectorCharge.crossKernel`, `PMKAutomaton.SectorCharge.cross_kernel`, `PMKAutomaton.SectorCharge.economy_type_mixing`, `PMKAutomaton.SectorCharge.embedding_odd`, `PMKAutomaton.SectorCharge.embedding_type_obstruction`, `PMKAutomaton.SectorCharge.fixed_mode_charge_obstruction`, `PMKAutomaton.SectorCharge.fixed_mode_type_obstruction`, `PMKAutomaton.SectorCharge.incidence_type_mixing`, `PMKAutomaton.SectorCharge.induced`, `PMKAutomaton.SectorCharge.lightEmbedding`, `PMKAutomaton.SectorCharge.mode`, `PMKAutomaton.SectorCharge.referenceCarrier`, `PMKAutomaton.SectorCharge.referenceClass`, `PMKAutomaton.SectorCharge.referenceEmbedding`, `PMKAutomaton.SectorCharge.reference_incidence`, `PMKAutomaton.SectorCharge.reference_pair`, `PMKAutomaton.SectorCharge.wire_changes_axis`, `PMKAutomaton.SectorCharge.wire_diagonal`, `PMKAutomaton.SectorCharge.wire_entry_zero_iff`

### `src/PMKAutomaton/TypedModes.lean`

`PMKAutomaton.TypedModes.old_placement_conflict`, `PMKAutomaton.TypedModes.old_placement_not_charge_equivariant`

## Changed declaration inventory

The following retained or replacement declarations changed text or type. This includes renamed coordinate diagnostics and typed migrations; it also includes proof-only adjustments.

- `src/PMAction/ClassAdmission.lean`: `Modes`, `observedGenerator`, `invariant_subsets`
- `src/PMAction/EvenComplement.lean`: `permH_uniform`, `uniform_ne_zero`
- `src/PMAction/LocalIsometricDynamics.lean`: `local_dependence`
- `src/PMAction/NativeDetuning.lean`: `gap_zero_iff`, `coordinate_swap_axes`, `coordinate_axis_crossings`, `coordinate_lepton_leaves_axis`, `coordinate_colour_reaches_axis_iff`
- `src/PMAction/SplitClassBlindFlip.lean`: `pulse_completed`
- `src/PMAction/StateIdentification.lean`: `exp_unitary`, `obs_of`, `observed`
- `src/PMConstants/CarrierRegisterChirality.lean`: `Payload`, `Modes`
- `src/PMConstants/ColourWallCrossing.lean`: `packet_agreement`, `coordinate_swap_fails_packet_colour`, `no_faithful_joint_encoding`, `wall_colour`
- `src/PMConstants/GenerationVacuumChoice.lean`: `vector_readout_fails`, `common_eigenvalue`, `unbroken_class_freedom`
- `src/PMElementaryParticles/ElectricChiralKick.lean`: `onLow`, `packetQ_hermitian`, `kickOn`, `swap_bank_coordinate`, `swapped_exposure_toll`
- `src/PMElementaryParticles/GenerationIndexBridge.lean`: `table`, `typed_class_support`
- `src/PMElementaryParticles/IsolatedExcitation.lean`: `VacuumLabel`, `OccupiedConfig`, `occupiedInput_acceptance`
- `src/PMElementaryParticles/TrialityWalk.lean`: `silent_root_counts`, `coordinate_swap_entry`, `beta_fixed_counts`, `TypedFamily`, `typedWilson`, `wilson_cross_class_zero`, `wilson_same_class`, `typedLinks`, `link_cross_class_zero`, `link_same_class`
- `src/PMElementaryParticles/WalkCharge.lean`: `free_links`
- `src/PMFlavor/LabelOrderComparison.lean`: `conjugation_tie`
- `src/PMFlavor/LightFlavourPreparation.lean`: `light_frame_exists`
- `src/PMFlavor/NativeFlavourCurrent.lean`: `Modes`, `charged_matrix`
- `src/PMFlavor/NativeFlavourPropagation.lean`: `Modes`, `preparation_isometry`
- `src/PMFlavor/NativeMassBasis.lean`: `diagonalizes_link`
- `src/PMFlavor/NativeReferenceFreedom.lean`: `wall_reference_eigenstate`
- `src/PMFlavor/WeakCurrentBridge.lean`: `modelCurrent_eq_PL`
- `src/PMHadrons/BetaCalibration.lean`: `betaNeutronLifetimeE8_pos`, `weakHazardFromCurrent_eq`, `weakHazardFromEntries_eq`, `typed_identity`, `weakCarrierEntry`, `weakCarrierEntry_eq_one`, `weakCarrierOperator`, `weakCarrierOperator_eq_one`, `weakCarrierOperator_apply`, `weakCarrierEntry_eq_diagonal`, `weakOperatorEntry`, `weakOperatorEntry_eq_one`, `weakCarrierOperator_offdiag_zero`
- `src/PMKAutomaton/AlignedAmplitude.lean`: `split_triple_link_nonzero`
- `src/PMKAutomaton/Interface.lean`: `principal_through_area_eq`
- `src/PMKAutomaton/Machine/ChiralRegisterCurrent.lean`: `referenceInput`, `reference_action`
- `src/PMKAutomaton/Machine/NativeLocalityBoundary.lean`: `second_block`, `two_not_near`
- `src/PMKAutomaton/Machine/RegisterInteraction.lean`: `evolution_readout`
- `src/PMKAutomaton/Machine/VectorEvenFrame.lean`: `range_iff_even`, `bankState`, `bank_even`
- `src/PMKAutomaton/NoGo.lean`: `exponential_fixes_kernel`, `no_rest_phase_reader`, `reference_tick_fixed`
- `src/PMKAutomaton/OddReferenceSource.lean`: `coordinate_stationary`, `load_record_coordinate`, `record_modes_distinct`, `odd_reference_population`, `odd_seed_train_restores`
- `src/PMKAutomaton/SectorCharge.lean`: `type`, `antipodal_readout`, `pure_type_odd_zero`, `lepton_pair`, `charge_odd_iff_zero`, `electric_from_carriers`, `reserved_axis_table`, `vector_class_admitted`
- `src/PMKAutomaton/SectorDisturbance.lean`: `odd_loader_changes`
- `src/PMKAutomaton/TypedModes.lean`: `displayed_type_not_conserved`, `zeroMode_light_equation`

## Verification and scope

Only `./build.sh lean <file>` checks were used, with one worker. Missing imported
OLeans were handled by source-composed or focused checks containing the exact
changed declarations and canonical factor definitions. These checks do not build
or refresh the library cache. Generic core, canonical typed geometry, flavour
abstractions, record loader, colour/walk constraints and typed consumers were
checked separately. A static re-grep checks deleted qualified APIs, export lists
and missing local imports. No full build or audit was run.

Physical admission of TypedModes, its occupied states, schedules, comparison
contracts and carrier rates remain open. The historical inventory is evidence of
the migration scope, not a live API map.
