# PMFlavor — open work

Order (OVERVIEW, Module map): the native event (B), then the sector frames (D), then re-derive each
comparison formula (A) from them.

## Upstream inputs first

- **The charged current is a transition between records; its Map is the open piece.** A decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is `MuonDecay.muonChannel`, whose rate is the full width) and the handoff weight is a channel's share of the total rate (`MuonTransition.handoffWeight`). A same-generation lepton current has Map `1` (lepton universality; `TauLeptonic` tests it). A generation-changing current needs its Map: the overlap of source and target records, PM-4's mismatch `K` (`2_ie_dynamics.tex`: `D = c K f`), under one of PM-4's three transfer types (`PersistenceMechanics.InformationTransfer.TransferMode`: boundary leak, capacity promotion, coordinate jump; |Vus|, |Vcb|, |Vub|). The records are in place (FC `RowRecord`); the quark records wait on FC's colour rows (ratios at one scale).
- **The wire carries only mixing.** Its diagonal weights are FC's rows (`tools/wire_tier_check.py`); its slot 0 is a zero mode lifted by FC's tier-0 unit. Cheap test (2026-12-06): the same wire in both sectors with FC's ratios on the diagonal (down `b/s = 54.03`, up `t/c` about 136 as a hint) gives `|V|` near the identity: `|Vus| = 0`, `|Vcb| = 0.0065` against `0.041`, `|Vub| = 0.0054` against `0.0038`. The diagonal weights do not make the mixing; it has to come from what differs between the sectors: the lift of slot 0 (the zero mode) and the sector's own wire (`kappa_O`, orientation, the coherent reading). Open: derive those per sector.

## Native charged-current event

- **The in-cycle amplitude κ₀ (2026-12-08).** `ConductionRule`: κ₀ = π/N over the N = 14
  type-preserving channels (6 colour vector carriers + 8 spinor; the count is proved,
  `HalfTurnMixing.quark_channels`). It rests on three readings (`HalfTurnAperture`): equal share
  across the vector and spinor orbits (Closure's one price, cited), the channels together carry the
  whole half-turn (normalization), and the transfer crosses the refresh through its half-turn
  (aperture). Data: |Vus| = 0.22434(29) (global average) against π/14 = 0.22440 (+0.2 sigma) and
  the finite-rotation reading sin(π/14) = 0.22252 (-6 sigma). So the generator reading holds for
  quarks. One rule for both sectors then gives sin²θ₁₂ = π/10 = 0.3142, not the supplied
  1/(2φ) = 0.3090: post-JUNO global 0.3085(73) puts π/10 at +0.8 sigma and 1/(2φ) at +0.1 sigma (JUNO
  first data 0.3092(87); e8p references added). Open: derive the normalization and aperture readings,
  and the quark/lepton amplitude-versus-probability split for the in-cycle transfer; then decide
  whether `PMNS.sineSquared 0` becomes π/10 (it changes `PMNSIntervals` and the PMNS e8p rows).

- **Zoom-out (2026-12-08): the event's shape is in place; three inputs are open.** `EventTransfer`
  has one event's label-change matrix `J κ` (three entries, one per carrier class), its unitary
  completion, and the cycle phase `Φ` (the only phase `J` can carry; `fc_corner`). The decay shape is
  PMAction `CompositeTransition` with Map `|V|^2` (`DecayChannel`). Open: the three amplitudes `κ c`
  (in-cycle: `ConductionRule`, a supplied aperture; other-wall node: `TransferAmplitude`;
  reference-wall node: none), the phase `Φ`, and the frames (whether the observed matrix is `J` or
  `U_uᴴ J U_d`). Two routes, to be decided by a constraint, not chosen:
  * amplitudes route: `V = J`, the `κ c` from carrier geometry;
  * frames route: `V = U_uᴴ U_d` from FC's rows. Its leading relations: |Vus| from sqrt(md/ms) =
    0.2238 and sqrt(mu/mc) = 0.0445 (matches `CKM.s12` at phi = 85.1 degrees); |Vtd/Vts| =
    sqrt(md/ms) = 0.224 against 0.207 (8 % high); |Vub/Vcb| = sqrt(mu/mc) = 0.045 against 0.093
    (factor 2 low). So the frames alone do not give the CKM at leading order; the event's own
    amplitudes are needed at least for the heavy entries.

- Bound the glue (generation-changing) amplitudes once the native event exists (from EP:
  `FootprintNoGo.generation_preserved_iff`); Decay needs the bound before inferring long lifetimes.

- Admit the current between catalogue modes and derive its label-change operator (`FlavourCurrent.charged_in_mass_basis`, `WeakCurrentBridge.modelCurrent_eq_PL`).
- Derive the companion update and directed firing amplitude for the in-cycle word (`InCycleEvent.selected_encode`, `companion_decodes`); the record's preparation is derived up to the carry (PMAction `RayPersistence`: one eigenspace per persisting record, PMAction TODO, Admission (a)).
- Derive the two node-edge amplitudes and their wall dependence; path admittance alone selects no physical matrix entry (`TransferAmplitude`, `VubSeriesPath.vub_is_path`).
- Derive a complete current readout or unitary completion; a nontrivial raw directed J is not an isometry (`EventTransfer.raw_isometry_iff`, `forward_completion`).
- Derive or eliminate the aperture and forward-composition inputs (`HalfTurnAperture.aperture_share`, `EventTransfer.forward_corner`).

## Selection, frames and phases

- Identify the wire's three coordinates (the Economy light operator, `OtherWallFlipEvent`/`CyclicSeesaw`) with the generation keys (`PMSubstrate.Generation`); the record side is done (KA `RecordLabels`: records carry a generation label that every on-site operator keeps). This is part of the frame item below.
- Derive the physical sector frames before interpreting J or comparing at U = I (`ReferenceSelection.invariant_cost_tie`, `NativeMassBasis.diagonalizes_link`). The sector energies are FC's rows; what is open is the frame (the record basis the current acts in).
- Derive a positive required transfer workload and identify the operational price with the native action; balance alone does not fix the amount (`TransferWorkLaw.zero_weight_minimum`, `policyOf_balanced`).
- Justify reference-cost invariance and uniqueness on the actual clock/reference background, plus the physical PMNS row/column map (the family order is now supplied by PMFermionConstants `MassHop.ladder_order`: index 1 first, 0 second, 2 third; check the mu-tau balance of indices 0 and 2 against it) (`ReferenceFlavour.reference_omitted_pair_balance`; `ExchangeConventions.reference_not_raw_clock_orbit`).
- Derive a CP flux and its orientation (with KA's orientation transport and factor-order law, `FixedWalk.same_order_masses_can_differ`: reversing each arrow can change spectra, reversing a whole word cannot); squared-entry costs tie conjugate branches (`ReferenceFlavour.conjugate_cost_tie`, `LinkFlux.flux_cyclic`).

## Comparison forms and outlets

- **GST check with FC's rows.** FC gives sqrt(md/ms) = 0.2238 and sqrt(mu/mc) = 0.0445; the form
  |Vus| = |sqrt(md/ms) - e^{i phi} sqrt(mu/mc)| matches `CKM.s12` = pi/14 at phi = 85.1 degrees.
  Derive phi (the relative phase of the two sectors' light mixings) from the wire, or show the form
  does not apply. Data point: the CKM triangle's own alpha = 180 - beta - gamma = 89.5 degrees
  (`TriangleAngles.sin2β_bounds`, `TriangleGamma.gamma_degrees`) gives |Vus| = 0.2278, 1.5 % above
  `CKM.s12`; the leading form is not exact at that level. The retired route (`TextureZeroReadout`, up rotation zero) gave ms/md = 19.196.

- Derive one on/off-axis in-cycle readout law; the supplied solar sine differs from the aperture share (`ConductionRule.sine_reading_differs`).
- Derive the atmospheric asymmetry from actual current strengths, not a common wall multiplier (`Theta23Wall.common_wall_cancels`, `wall_only`).
- Identify the reactor and dressing outlets as one physical channel count, then derive their readout (`PMNSGeometry.reactor_role_form`, `DressingChannels.dilation_three`).
- Derive the common outlet scalar on the admitted quark channels and its muon calibration (`DressingInheritance.calibrated_contact_deficit`); the spectral/chiral scales come from the selected PMAction generator.
- Identify which comparison formulas equal native outputs before treating CKM, Wolfenstein or PMNS rows as physical predictions (`FlavourInvariants`, `Values`).

## Radiative flavour change

- Derive μ → eγ suppression from the native current, mixing and loop kernel (the muon is a composite of five lines, FC `RowRecord.muonComposite`; its decay shape is `CompositeTransition`); [EP labels permit it](../PMElementaryParticles/OVERVIEW.md#label-selection-rules), while `CatalogueSelection.radiative_template` supplies no amplitude or suppression.
