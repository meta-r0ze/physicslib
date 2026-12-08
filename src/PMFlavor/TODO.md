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
| quark 23, abs Vcb | (pi + chi)/(Z - D pi) | not identified | supplied, +0.2 sigma |
| lepton 23, sin2 theta23 | 1/2 + pi/42 | balance plus a share | supplied, +1.2 sigma |

Most of what is hard here is KA's open work (the second section). Do those in KA first.

## Flavor-native (doable now)

- **|Vcb|'s path.** `(π + χ)/(Z − Dπ)` is no series or parallel path of the node pieces
  (`E8PConstants.CandidateTests.vcb_not_two_leg`, `promo_rules_excluded`). To 0.05 % it is
  `Z_p(1)/Z_p(T − D)`, with `Z_p(p) = πp + χ` the capacity and map pillars of `PMSubstrate.impedance`
  at period `p` (`T = 43`). Hint: each transfer type may pay a subset of the node's six pillars, so
  the promotion (reference-wall) transfer would read capacity and map; this ties it to KA's Map
  pillar (below). The data (0.0411(12)) do not separate nearby forms.
- **The lepton 23 balance.** The lepton 23 entry is a balance, not a path: maximal `1/2 = 1/χ`
  (`PMNSGeometry.bareBisection`, the μ-τ balance of the sum rule `ReferenceFlavour.paper_on_rule`)
  plus a share `π/42`. Derive the balance, then the share (`42` reads as `2(ν + σ)` or `T − 1`;
  nothing selects one; a common wall multiplier cancels, `Theta23Wall.common_wall_cancels`). The quark 23 has no balance (FC's second and third rows are hierarchical).
- **The 13 leg reading.** `readout_quark_13` reads the series path `[Z, Z, π]` as `G`; derive why the
  other-wall jump has two node legs and one boundary (`TransferAmplitude`, `VubSeriesPath`).
- **The outlet event premise.** The reactor and the dressing share one outlet law
  (`PMNSGeometry.reactor_event_outlets`, `DressingEvent.event_law_spatial`): a transfer out of the
  three-generation block is a registered event. Derive it once (it is also the VEV's,
  `PMConstants.VevEvent`).
- **Decay channel Map.** State `PersistenceMechanics.Decay.DecayChannel`'s Map for a
  generation-changing current as `G ^ n` (`EventPassages.event_probability`) and check the muon and
  tau channels (`n = 1`, Map `1` same-generation, `TauLeptonic`).
- **Top check.** t is not read by colour (FC `TopReading.top_unread`), so a t event has no owner and
  `n = 1`. Untestable now (|Vtb| from single top is 1.0(0.04)); |Vtd|, |Vts| come from B mixing
  (`n = 2`).
- Derive the common outlet scalar on the admitted quark channels and its muon calibration
  (`DressingInheritance.calibrated_contact_deficit`).
- Identify which comparison formulas equal native outputs before treating CKM, Wolfenstein or PMNS
  rows as physical predictions (`FlavourInvariants`, `Values`).

## Blocked on KA

Each item names the KA work it waits on (KA TODO, "What Flavor needs").

- **Order inside one event** (KA: factor order, `SubstrateSchedule`). `EventTransfer.forward_corner`:
  the two-step amplitude splits between |Vub| and |Vtd| by `w`. With the PM amplitudes and
  `Φ = 68.2°`, `w = 0` (the refresh's own class-`0` change first) fits both (0.00361, 0.00861 against
  0.00382(20), 0.00860(20)); `w = ½` is `+4σ` and `−19σ`; `w = 1` swaps them. Derive `w = 0` from the
  tick's factor order.
- **The phase** (KA: orientation transport and factor order, `FixedWalk.orientation_classes`,
  `same_order_masses_can_differ`). The event has one phase, the cycle holonomy `Φ`; `fc_corner` is
  the standard |Vtd| law with `Φ = δ`. The CKM `δ = arctan(σ/χ)` and the right-triangle reading
  (`α = 90°`, `δ = 67.73°`) both fit (γ 68.2 or 67.7 against 65.9(3.4); sin 2β 0.702; J 3.02e-5).
  No CKM entry equality plays the PMNS sum rule's role. Derive `Φ` and its CP orientation (CP flux,
  `ReferenceFlavour.conjugate_cost_tie`, `LinkFlux.flux_cyclic`); then the PMNS sum-rule phase
  from the same `Φ`.
- **Frames** (KA: key-to-family map). Whether the observed matrix is `J` or `U_uᴴ J U_d`
  (`ReferenceSelection.invariant_cost_tie`, `NativeMassBasis.diagonalizes_link`); the wire's three
  coordinates as generation keys (`OtherWallFlipEvent`, `CyclicSeesaw`); the PMNS row/column map
  (`ReferenceFlavour.reference_omitted_pair_balance`, FC `MassHop.ladder_order`). Tests so far:
  the frames alone do not give the CKM (|Vub/Vcb| = sqrt(mu/mc) = 0.045 against 0.093); the same
  wire in both sectors gives |V| near the identity (`tools/wire_tier_check.py`); GST matches
  `CKM.s12` at a relative phase 85.1 degrees.
- **The current's Map as a record overlap** (KA: the Map pillar, colour evolution). PM-4's mismatch
  `K` (`D = c K f`) must equal `G ^ n`; the records are FC `RowRecord`.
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
