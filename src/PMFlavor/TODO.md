# PMFlavor — open work

**What Flavor is (2026-12-08).** The charged-current event on KA's node network. A generation-changing
event moves a record from one generation to another; its weight is the conductance `G` of the path
between them, built from the node pieces (through weight `α = 1/Z`, the half-turn aperture `π`, the
unit boundary crossed `π` or run along `1/π`, legs in series, channels in parallel). The passage
count reads `G` as an amplitude for a coloured record and a probability for a lepton
(`ConductionRule.readout`, `PMHadrons.EventPassages`). PM-4's three transfer types are three kinds
of path. The matrix is the unitary completion of the three amplitudes, ordered inside the event;
its phase is the event's one holonomy (`EventTransfer`).

Status of the six inputs:

| Entry | Form | Path | Status |
|---|---|---|---|
| quark 12, abs Vus | pi/14 | in-cycle share (14 channels) | cited readings (Closure, PM-4), +0.2 sigma |
| lepton 12, sin2 theta12 | pi/10 | in-cycle share (10 channels) | same, +0.8 sigma |
| quark 13, abs Vub | 1/(2Z + pi) | two node legs and the boundary in series | path form; leg reading open, -1.1 sigma |
| lepton 13, sin2 theta13 | 3/Z | three spatial outlets in parallel | event law (shared with the dressing), -0.1 sigma |
| quark 23, abs Vcb | (pi + chi)/(Z - D pi) | one-cell envelope over a leg with the covering saved (`PromotionPath`) | lead; why one leg open, +0.2 sigma |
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
    γ = 90° (excluded); the α = 90° split is not a counting statement (`forward_corner`).
  * Not from carrier translations or the schedule alone: `tools/cycle_carrier_phase.py` (translations,
    no rotation path), `PMKAutomaton.MaximinRefresh` (service times, no transport).
  * Left, from motion: the node-crossing spinor hop, which has a time-axis component `±1`
    (`PMConstants.ExchangeAxis.spinor_touch`) and so is not an in-wall `αⱼ` hop. Its phase is the
    walk's own time step, carried on each of the six legs (`LinkFlux.flux_cyclic`: flux `= ū⁶`).
    Derive that step's phase from the walk (KA), then the PMNS sum-rule phase from the same object
    (`ReferenceFlavour.conjugate_cost_tie`).
  * Quick tests (2026-12-10), all negative: the base `V_us V_cb` (reference wall) orthogonal to the
    jump `V_ub` (other wall) gives γ = 90° (excluded), the same as counting; opposite-chirality legs
    in `kronC` give a real product with or without the conjugate (`±1`), so no bug there; an aperture
    `χ + iσ` gives the supplied δ but |V_cb| `+4.7%`; a reactive boundary `2Z + iπ` gives `0.66°`.
    The walls from existing definitions (`GenerationCurrent`: on the reference wall a change goes
    `g → g − 1`; its reverse, made by the conjugate event, runs the other wall's way): `V_ub` (entry
    `2 ← 0`) is the event's forward jump; `V_td` (entry `0 ← 2`) is the event's forward two-step
    `κ₀κ₂` (reference wall) plus the conjugate's reverse jump `−κ̄₁` (other wall's orientation). So
    the opposite-wall pair is inside `V_td`, and "opposite walls do not interfere" gives γ = 90°
    again, excluded. The data need those two terms to interfere with phase `Φ ≈ 67°`: the phase is a
    real relative phase between the forward two-step and the conjugate's reverse jump.
  * Fallback inside Flavor: a fourth modulus from a path (`|V_td|`, `n = 2` via B mixing) fixes Φ by
    unitarity.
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
