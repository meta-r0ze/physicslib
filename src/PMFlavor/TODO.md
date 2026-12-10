# PMFlavor — open work

What Flavor is: OVERVIEW. Status of the six inputs:

| Entry | Form | Path | Status |
|---|---|---|---|
| quark 12, abs Vus | pi/14 | in-cycle share (14 channels) | cited readings (Closure, PM-4), +0.2 sigma |
| lepton 12, sin2 theta12 | pi/10 | in-cycle share (10 channels) | same, +0.8 sigma |
| quark 13, abs Vub | 1/(2Z + pi) | two node legs and the boundary in series | path form; rests on KA adjacency, -1.1 sigma |
| lepton 13, sin2 theta13 | 3/Z | three spatial outlets in parallel | event law (shared with the dressing), -0.1 sigma |
| quark 23, abs Vcb | (pi + chi)/(Z - D pi) | one-cell envelope over a leg with the covering saved (`PromotionPath`) | lead; rests on KA adjacency and the one-cell aperture, +0.2 sigma |
| lepton 23, sin2 theta23 | 1/2 + pi/42 | balance plus a share | supplied, +1.2 sigma |

Most of what is hard here is KA's open work (the second section). Do those in KA first.

## Flavor-native (doable now)

- **The node paths (|Vcb| and the 13 leg).** The missing execution is tracked once in KA TODO,
  Node machine, **Adjacency execution**. `TransferGraph` supplies wall incidence, not a timed
  primitive path. KA `MaximinRefresh` proves the balanced service layer, but both tied stream
  families and all conditional reference quotas remain. No class-one/class-two change is mapped
  to a primitive service. The two-leg incidence theorem remains `LinkKronComparison.two_leg_from_incidence`.
  Flavor's remaining aperture question is why the promotion uses one cell's envelope
  (`PromotionPath.vcb_eq`); the conductance formulas are unchanged.
- **The lepton 23 balance.** The lepton 23 entry is a balance, not a path: maximal `1/2 = 1/χ`
  (`PMNSGeometry.bareBisection`, the μ-τ balance of the sum rule `ReferenceFlavour.paper_on_rule`)
  plus a share `π/42`. Derive the balance, then the share (`42` reads as `2(ν + σ)` or `T − 1`;
  a common wall multiplier cancels, `Theta23Wall.common_wall_cancels`). Lead (2026-12-10): the
  observable is the μ–τ asymmetry `2 sin²θ₂₃ − 1 = π/21` (`Theta23Wall.asym_is_theta23`), a
  half-turn over `21` channels, the in-cycle share's form (`HalfTurnAperture`: the aperture is
  always the half-turn; a full turn over `T − 1` has no role in the library). So `21 = ν + σ` (the
  sector's carriers plus the `σ` directions a line part holds, `StrangeCarrier.lineFootprint`; the
  same `ν + σ` as PMAtoms `AlphaFinite.alphaCostScale`). Derive which channels a 23 transfer may use. The quark 23 has no balance (FC's second and third rows are hierarchical).
- **Frames** (no longer blocked: the address tie is the wall-name convention, the glue steps are
  `GenerationCurrent`, the family order is FC `MassHop.ladder_order`). Whether the observed matrix is `J` or `U_uᴴ J U_d`
  (`ReferenceSelection.invariant_cost_tie`, `NativeMassBasis.diagonalizes_link`); the wire's three
  coordinates as generation keys (`OtherWallFlipEvent`, `CyclicSeesaw`); the PMNS row/column map
  (`ReferenceFlavour.reference_omitted_pair_balance`, FC `MassHop.ladder_order`). Tests so far:
  the frames alone do not give the CKM (|Vub/Vcb| = sqrt(mu/mc) = 0.045 against 0.093); the same
  wire in both sectors gives |V| near the identity (`tools/wire_tier_check.py`); GST matches
  `CKM.s12` at a relative phase 85.1 degrees.
- **Top check.** t is not read by colour (FC `TopReading.top_unread`), so a t event has no owner and
  `n = 1`. Untestable now (|Vtb| from single top is 1.0(0.04)); |Vtd|, |Vts| come from B mixing
  (`n = 2`).
- Derive the common outlet scalar on the admitted quark channels and its muon calibration
  (`DressingInheritance.calibrated_contact_deficit`).
- Identify which comparison formulas equal native outputs before treating CKM, Wolfenstein or PMNS
  rows as physical predictions (`FlavourInvariants`, `Values`).

## Blocked on KA

Each item names the KA work it waits on (KA TODO, "What Flavor needs").

- **The CKM phase Φ (one problem; KA item 1).** Status by route:
  * Supplied: `δ = arctan(σ/χ) = 68.20°` (`CKM`, `CPPhases`) is a guess, not a derivation. The
    right-triangle reading (α = 90°) gives `67.10°` from the three derived conductances. Both fit
    γ = `65.9(3.4)°`.
  * Not from in-wall motion: an in-wall hop on one chirality is a quarter turn, and quarter turns
    cancel in every reduced coupling (`PMAction.WallHopPhase.quarter_turns_cancel`).
  * Not from counting alone (tested 2026-12-10): forward composition (`EventTransfer.counted_event_corner`)
    fixes the order inside the event but leaves Φ free; "distinct events add in probability" gives
    γ = 90° (excluded); the α = 90° split is a removal count, not an added event (below).
  * Not from carrier translations or the schedule alone: `tools/cycle_carrier_phase.py` (translations,
    no rotation path), `PMKAutomaton.MaximinRefresh` (service times, no transport).
  * Quick tests (2026-12-10), all negative: an aperture `χ + iσ` gives the supplied δ but |V_cb|
    `+4.7%`; a reactive boundary `2Z + iπ` gives `0.66°`; opposite-chirality legs in `kronC` give a
    real product (`±1`). Walls (`GenerationCurrent`): `V_ub` (entry `2 ← 0`) is the event's forward
    jump; `V_td` (entry `0 ← 2`) is the forward two-step `κ₀κ₂` (reference wall) plus the conjugate
    event's reverse jump `−κ̄₁` (other wall's orientation; `EventTransfer.fc_corner`). "Opposite walls
    do not interfere" and "base `V_us V_cb` orthogonal to `V_ub`" both give γ = 90°, excluded.
    **Open question:** the relative phase Φ between `κ₀κ₂` and `−κ̄₁` inside `V_td` (data: about 67°).
  * **Reverse jump as a removal (2026-12-10; `EventTransfer`, section "The reverse jump as a
    removal").** Every two-step net displacement is class `1`; its `32` minimal ones are exactly
    the class-`1` jumps (`jump_in_two_step`), so the reverse jump's transitions are a strict subset
    of the two-step's. Removal subtracts (`EventCount.removal_subtracts_weight`), so
    `|V_td|² = |κ₀κ₂|² − |κ₁|²` and `Re(κ₀κ₁κ₂) = |κ₁|²` (`removal_corner`): `cos Φ = |κ₁|/|κ₀κ₂|`,
    Φ = `67.10°` (the α = 90° triangle). The excluded "distinct events add" test booked the
    conjugate as an addition (γ = 90°). Named reading: the per-transition weights are the readout
    weights (hypotheses `hB`, `hA`). Left: replace the supplied `CKM.δ = arctan(σ/χ)` with
    `arccos(s₁₃/(s₁₂|V_cb|))` and move every numeric certificate that reads it (`CPPhases`,
    `FlavourInvariants.delta_eq_`, `TriangleAngles`, `TriangleGamma`, `Wolfenstein`,
    `WolfensteinBar`, `Downstream`, `JarlskogReview`, `CKMDressing`, `LinkFlux`, `Values`, e8p).
    The sign of Φ stays with the CP-orientation readout.
  * Node-motion test (`NodeHopPhase`): `ExchangeAxis.spinor_touch` concerns the internal/reference
    axis, not the spacetime clock component. The existing internal embedding has zero spacetime
    chart components. A clock-axis beta coefficient and the extra-wall directed hop have zero
    same-chirality sandwiches; the latter is nilpotent, not a unitary phase. The complete beta
    step has phases set by its supplied duration. Left: construct the node-event operator and
    its carrier/spacetime/clock intertwiner before assigning any leg phase.
  * Loop test (`NodeHopPhase.mixed_flux`): cancelling the vector legs leaves four node-leg
    phases, `conj(u1*u2)^2`, or `conj(u)^4` for equal node phases. `LinkFlux.flux_cyclic`'s
    `conj(u)^6` is the different all-six-wall-side ansatz. Neither selects a phase in either
    sector. Left: derive the complex node legs and their CKM/PMNS readout, rather than assign
    a spectral mode or a spin half-angle to the carrier class.
  * Period-21 test: the sum `nu + sigma` counts labels; no node-motion successor on them is
    defined. The tool finds no 21-orbit in the prescribed native spinor operations or static
    marker walks. `NodeHopPhase.clock_forbids_21` rules out a full 21-tick return when each tick
    advances the 43-clock. Left: exhibit a node operator and a physical projected 21-cycle
    before using that angle; neither the atmospheric asymmetry nor a count supplies it.
  * Covering holonomy (tested 2026-12-10, negative): one spin-half cover of a sphere carries `πχ =
    2π` (FC `LightPair`), so a spinor's factor is `e^{iπχ/2} = −1`; whether the promotion's covering
    is saved or not changes the relative phase of the two `V_td` terms by `0` or `π`, not `67°`.
  * Ranked next tests (working details and completed tests: `NodeHopPhase` docstring,
    `tools/node_hop_phase.py`):
    1. **Protocol/Map: node Berry transport.** Supply a selected path, eigenline and carrier-to-spin
       intertwiner (`WalkSpinTransport`, `PinAction`, `ParallelTransport`, `LinkFlux`). The existing
       specified spin loop gives minus identity; no node connection is selected.
    2. **Toll / Rule 3: an independent fourth modulus.** Derive a B-mixing two-passage path.
       `NodeHopPhase.fourth_modulus_cos` gives the inversion; `Wolfenstein.Vtd_re`/`Vtd_im`
       already read CKM's supplied phase, so reusing them is circular.
    3. **Map / Rule 2: reference-phase constraint.** Supply the physical phase boundary condition.
       `InformationTransfer` stores phase as an input; `channel_phase_free` proves rate and
       admission are phase-blind at fixed cost. Existing phase readouts respond to a supplied
       phase; unconstrained positive repair cost favours zero flag.
    4. **Rule 3: reactive node impedance.** Supply a complex frequency response and reference load.
       `ImpedanceMatching`, `MassInterfaceCavity` and `WallImpedanceModel` currently give real
       coefficients, not a continuous reflection phase. A constant reactive boundary `2Z + iπ` is
       already excluded (`0.66°`).
    5. **Clock/Protocol: selected program and mode.** Identify the node event with an existing
       `RootTransferPhase` / `CompletedCarrierPhase` program and derive its rate and duration.
       Those circuits exist, but a prescribed angle or a free spectral mode is not a selection.

- **Admission and completion** (KA: sector admission, receiver contract). Admit the current between
  catalogue modes (`FlavourCurrent.charged_in_mass_basis`, `WeakCurrentBridge.modelCurrent_eq_PL`);
  a complete readout or unitary completion (`EventTransfer.raw_isometry_iff`,
  `forward_completion`); the companion update of the in-cycle word (`InCycleEvent.selected_encode`).
- **Transfer workload** (KA: node machine, workload × width). Derive a positive required workload
  and its price (`TransferWorkLaw.zero_weight_minimum`, `policyOf_balanced`).
- **Reference-cost invariance** on the clock/reference background (`ExchangeConventions.reference_not_raw_clock_orbit`).

## Downstream needs

- Bound the glue (generation-changing) amplitudes once the event exists (EP
  `FootprintNoGo.generation_preserved_iff`); Decay needs the bound before inferring long lifetimes.
- Derive μ → eγ suppression from the current, mixing and loop kernel (FC `RowRecord.muonComposite`,
  `CompositeTransition`); `CatalogueSelection.radiative_template` gives no amplitude.
- Keep both first-row readings visible downstream: `PMHadronsDecay.TauHadronic` reports
  `RtauUndressed`/`BeUndressed` (raw `vud`, `vus`) and `RtauDressed`/`BeDressed` (uniform `q`,
  `q² = 515/516`), neither canonical. Data pulls are in e8p (`tau_be_*`, `r_tau_*`, `tau_lifetime_s_*`).
