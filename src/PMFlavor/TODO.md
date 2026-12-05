# PMFlavor — open work

- Derive the physical zero-mode texture frame and its next-order off-diagonal perturbation, including any third-state coupling. Prove an up-rotation error and the charged-current identification before applying `TextureZeroReadout.DownSectorCarriesCabibbo`; resolve whether the aperture is an angle or a sine entry for that readout.

[SCOPE](../../SCOPE.md#named-premises) records the inputs. The [EP catalogue](../PMElementaryParticles/OVERVIEW.md#catalogue) owns particle identification.

## Upstream inputs first

- Derive physical typed-sector admission, its reference/current contract and event price. Generic record and transport identities alone do not supply these inputs.

## Native charged-current event

- Admit the current between catalogue modes and derive its label-change operator (`FlavourCurrent.charged_in_mass_basis`, `WeakCurrentBridge.modelCurrent_eq_PL`).
- Derive the wall-record preparation, companion update and directed firing amplitude for the in-cycle word (`InCycleEvent.selected_encode`, `companion_decodes`).
- Derive the two node-edge amplitudes and their wall dependence; path admittance alone selects no physical matrix entry (`TransferAmplitude`, `VubSeriesPath.vub_is_path`).
- Derive a complete current readout or unitary completion; a nontrivial raw directed J is not an isometry (`EventTransfer.raw_isometry_iff`, `forward_completion`).
- Derive or eliminate the aperture and forward-composition inputs (`HalfTurnAperture.aperture_share`, `EventTransfer.forward_corner`).

## Selection, frames and phases

- Derive the physical sector frames before interpreting J or comparing at U = I (`ReferenceSelection.invariant_cost_tie`, `NativeMassBasis.diagonalizes_link`).
- Derive a positive required transfer workload and identify the operational price with the native action; balance alone does not fix the amount (`TransferWorkLaw.zero_weight_minimum`, `policyOf_balanced`).
- Justify reference-cost invariance and uniqueness on the actual clock/reference background, plus the physical PMNS row/column map (`ReferenceFlavour.reference_omitted_pair_balance`; `ExchangeConventions.reference_not_raw_clock_orbit`).
- Fill the physical family column of the placed-index table from below: PMFermionConstants `MassHop` proves that a generation's key is the key of its L-to-R mass hop (`hop_key`), whose clock advance is 1, 1/2, 3/2 ticks on average at placed indices 0, 1, 2 (`hop_readings`). If index 1 (reference) is the electron family, as the reference balance of indices 0 and 2 suggests, the order is e < clock < neither. A derived hop-to-mass rule in PMFermionConstants would fix the column and the PMNS row map without a supplied mu-tau reading.
- Derive a CP flux and its orientation; squared-entry costs tie conjugate branches (`ReferenceFlavour.conjugate_cost_tie`, `LinkFlux.flux_cyclic`).

## Comparison forms and outlets

- Derive one on/off-axis in-cycle readout law; the supplied solar sine differs from the aperture share (`ConductionRule.sine_reading_differs`).
- Derive the atmospheric asymmetry from actual current strengths, not a common wall multiplier (`Theta23Wall.common_wall_cancels`, `wall_only`).
- Identify the reactor and dressing outlets as one physical channel count, then derive their readout (`PMNSGeometry.reactor_role_form`, `DressingChannels.dilation_three`).
- Derive the common outlet scalar on the admitted quark channels and its muon calibration (`DressingInheritance.calibrated_contact_deficit`); the spectral/chiral scales come from the selected PMAction generator.
- Identify which comparison formulas equal native outputs before treating CKM, Wolfenstein or PMNS rows as physical predictions (`FlavourInvariants`, `Values`).

## Radiative flavour change

- Derive μ → eγ suppression from the native current, mixing and loop kernel; [EP labels permit it](../PMElementaryParticles/OVERVIEW.md#label-selection-rules), while `CatalogueSelection.radiative_template` supplies no amplitude or suppression.
