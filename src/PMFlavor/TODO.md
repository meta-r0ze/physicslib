# PMFlavor — open work

Priority order (reviewed 2026-12-08). Each section lists its items most-leveraged first.

## Zoom-out (2026-12-08): six mixings, one readout rule

Every mixing input is a conductance (aperture over length, PM's Ohmic reading), and the two sectors
read it differently:

| Entry | Form | Path | Read as | Pull |
|---|---|---|---|---|
| quark 12, abs Vus | pi/14 | in-cycle share, 14 channels | amplitude | +0.2 |
| lepton 12, sin2 theta12 | pi/10 | in-cycle share, 10 channels | probability | +0.8 |
| quark 13, abs Vub | 1/(2Z + pi) | two node legs and the boundary, in series | amplitude | -1.1 |
| lepton 13, sin2 theta13 | 3/Z | three one-leg channels in parallel | probability | -0.1 |
| quark 23, abs Vcb | (pi + chi)/(Z - D pi) | not identified | amplitude | +0.2 |
| lepton 23, sin2 theta23 | 1/2 + pi/42 | maximal plus a share | probability | +1.2 |

So the amplitude-versus-probability split is not per entry and not the node's leg count: the quark
13 path has two legs and the lepton 13 path one, yet both read their conductance `G` directly, the
quark as `|V| = G` and the lepton as `|U|² = G`. It is one sector-wide rule: a lepton transition is
one passage (Landauer, probability `G`); a quark transition has probability `G²`, a coincidence of
two passages. Tried and failed: the refresh as a node with leg counts (Kron series gives π/28), and
the time-orientation count (the electron closes on both orientations, as d does:
`MassHop.closing_orientations`). The second passage is the open question; candidates to test: the
colour line's partner, the hadron's other closing record.

## 1. The readout rule (highest leverage: fixes the reading of five of the six entries)

- Derive the sector readout (`ConductionRule.readout`: colour amplitude `G`, lepton-axis
  probability `G`). It is one definition, and the four entries with identified paths follow from
  it (`readout_quark_12`, `readout_lepton_12`, `readout_quark_13`, `readout_lepton_13`).

  **Zoom-out (2026-12-08).** The question is why a quark event has probability `G²` and a lepton
  event `G`. The data force the split for these `G`s (all-amplitude gives sin²θ₁₂ = 0.099;
  all-probability gives |Vus| = 0.474). Candidates, with what each needs:
  * *Channel property* (on-axis passage vs off-axis link). Fails as stated: both sectors share the
    8 spinor channels, and the share π/N is over all channels, so the readout cannot be a property
    of the channel. It has to be a property of the record.
  * *Node leg count* (`NodeElimination`). Fails: the Kron series rule gives π/28, and the quark 13
    and lepton 13 paths have different leg counts yet read the same way within a sector.
  * *Time orientations.* Fails: the electron closes on both orientations, as d does.
  * *Colour restoration* (the refresh flips colour). Fails: the refresh is the doublet sign on
    every axis (`RefreshLabel.refresh_same_axis`), the same for both sectors.
  * *Gap regime* (hierarchical spectrum: amplitude = coupling/gap; degenerate: probability = share).
    Needs a neutrino spectrum, which the library does not have; the charged leptons are as
    hierarchical as the quarks. Weak.
  * *GST* (|Vus| = sqrt(md/ms)): would make the quark probability a hold ratio, (π/14)² = md/ms,
    so ms/md = 196/π² = 19.86 against FC's 19.965 (both inside FLAG 19.89(48)). It relocates the
    square, it does not explain it.
  * **Passages per event (adopted as the candidate, `ConductionRule.passages`,
    `readout_sq_passages`).** Probability `G ^ n` with `n` the records the event moves across the
    interface. A lepton is its own owner, `n = 1`. A colour record runs inside a composite that owns
    its closing path (FC `CoveringAtRest`, `BoundaryHolonomyOwnsPath`: the runner includes, the
    owner saves), so the event moves runner and owner, `n = 2`. It uses only cited FC readings,
    it is a property of the record (as required), and it gives the Map of item 5 directly.
  Done (b): `PMHadrons.EventPassages` derives the count from colour neutrality (a coloured
  carrier is never its own colour-neutral record, so its owner is a separate record;
  `eventPassages_eq_passages`). (a) is Closure (cited): the node prices no internal label, so the owner
  crosses at the runner's weight, and independent crossings give `G²`
  (`EventPassages.event_probability`, `coloured_event_probability`). Left: the top check. t is not read by colour (FC
  `TopReading.top_unread`), so a t event has no owner and `n = 1`: |Vtb|² = G_tb, and t-row
  entries measured in top decays read as probabilities. Current data (|Vtb| from single top, about
  1.0(0.04)) cannot test it; |Vtd|, |Vts| come from B mixing (b composites, `n = 2`). Test: t is not read by colour
  (FC `TopReading.top_unread`), so a top event has no owner and the reading predicts `n = 1`
  for t-row transitions measured in top decays (single top, `t → b W`); |Vtd|, |Vts| come from
  B mixing (b composites) and keep `n = 2`.
- **The in-cycle amplitude κ₀.** `ConductionRule`: κ₀ = π/N over the type-preserving channels
  (N = 14 for quarks, 10 for leptons; counts proved, `HalfTurnMixing`). The quark data fix the
  generator reading (π/14 = 0.22440 against |Vus| = 0.22434(29); sin(π/14) is -6 sigma), and the one
  rule for both sectors gives the solar angle `PMNS.sineSquared 0 = π/10` (adopted 2026-12-08;
  +0.6 sigma to JUNO first data, +0.8 sigma to the post-JUNO global fit). The three candidate readings
  now reduce to two cited ones (`HalfTurnAperture.in_cycle_share`): Closure's equal share, and PM-4's
  interface-limited boundary conduction across the unit boundary (the boundary the node paths run
  along, `across_along_dual`). Open: the readout rule (item above).

## 2. The 23 entries (the least understood)

- **Zoom-out (2026-12-08): the 23 entries are not a pair.** The 12 and 13 entries are one path
  read two ways (passages). The 23 entries differ in kind: the lepton one is a balance, maximal
  `1/2 = 1/χ` (`PMNSGeometry.bareBisection`, the same μ-τ balance as the sum rule
  `ReferenceFlavour.paper_on_rule`) plus a share `π/42`; the quark one is a small conductance-shaped
  number with no balance (the quark second and third rows are FC-hierarchical). So |Vcb| belongs
  with the conductance family (find its path, read it with `G`), and the lepton 23 belongs with the
  balance (derive why the μ-τ pair balances, then the `π/42` strain).

- Identify |Vcb|'s path: `(π + χ)/(Z − Dπ)` is not a series or parallel path of the node pieces
  (`E8PConstants.CandidateTests.vcb_not_two_leg`, `promo_rules_excluded`). Cheap test (2026-12-08):
  `Z = πT + χ + (small terms)` with period `T = 43` (`PMSubstrate.geometricIndex_exact`), so the
  form is, to 0.05 %, `Z_p(1)/Z_p(T − D)` with `Z_p(p) = πp + χ` the capacity and map terms at
  period `p`: a ratio of two node impedances (a divider), not a path conductance. Under the readout
  rule a quark amplitude is a conductance; a divider ratio is one if the promotion's two nodes
  share one current. Candidate only; the data (0.0411(12)) do not separate it from nearby forms
  (`(π+χ)/(Z − Dπ − χ)` is +0.7 sigma).
- Derive the two node-edge amplitudes and their wall dependence; path admittance alone selects no physical matrix entry (`TransferAmplitude`, `VubSeriesPath.vub_is_path`).
- The lepton 23 share `π/42` has two E8 readings, `2(ν + σ) = 42` (`PMNSGeometry.capacityBasin`)
  and `T − 1 = 42` (period minus one); nothing selects one yet.
- Derive the atmospheric asymmetry from actual current strengths, not a common wall multiplier (`Theta23Wall.common_wall_cancels`, `wall_only`).

## 3. Phases

- Derive a CP flux and its orientation (with KA's orientation transport and factor-order law, `FixedWalk.same_order_masses_can_differ`: reversing each arrow can change spectra, reversing a whole word cannot); squared-entry costs tie conjugate branches (`ReferenceFlavour.conjugate_cost_tie`, `LinkFlux.flux_cyclic`).
- The CKM phase `δ = arctan(σ/χ)` (`CKM`) and the PMNS sum-rule phase (`ReferenceFlavour`) are
  separate readings; the native event has one phase, the cycle phase `Φ` (`EventTransfer`). Derive
  both from `Φ`. Cheap tests (2026-12-08): `fc_corner` is the standard `|V_td|` law with `Φ = δ`,
  so the CKM `δ` is the quark cycle phase at leading order. `δ = arctan(5/2) = 68.20°` gives the
  triangle angle `α = 89.54°`; a right triangle (`α = 90°`) would give `δ = 67.73°`. The γ data
  (±3°) do not separate them. No CKM entry equality (all 36 pairs, `δ ∈ [0, π]`) plays the role of
  the PMNS sum rule `|U_μ2| = |U_τ2|`: none has a solution with the PM angles. So the quark phase
  needs its own constraint. The right-triangle candidate is a magnitude relation, like the PMNS
  sum rule (`cos δ ≈ R_b = |Vub|/(λ|Vcb|)` at leading order); both candidates give sin 2β = 0.702
  (-0.6 sigma), J = 3.02e-5 (-0.8 sigma), γ = 68.2 or 67.7 degrees (data 65.9(3.4)). The data do
  not choose; a PM reason must.

## 4. The native event and its frames

- **Zoom-out (2026-12-08): the event's shape is in place; three inputs are open.** `EventTransfer`
  has one event's label-change matrix `J κ` (three entries, one per carrier class), its unitary
  completion, and the cycle phase `Φ` (the only phase `J` can carry; `fc_corner`). The decay shape is
  PMAction `CompositeTransition` with Map `|V|^2` (`DecayChannel`). Open: the three amplitudes `κ c`
  (in-cycle: `ConductionRule`, π/N, readings open; other-wall node: `TransferAmplitude`;
  reference-wall node: none), the phase `Φ`, and the frames (whether the observed matrix is `J` or
  `U_uᴴ J U_d`). Two routes, to be decided by a constraint, not chosen:
  * amplitudes route: `V = J`, the `κ c` from carrier geometry;
  * frames route: `V = U_uᴴ U_d` from FC's rows. Its leading relations: |Vus| from sqrt(md/ms) =
    0.2238 and sqrt(mu/mc) = 0.0445 (matches `CKM.s12` at phi = 85.1 degrees); |Vtd/Vts| =
    sqrt(md/ms) = 0.224 against 0.207 (8 % high); |Vub/Vcb| = sqrt(mu/mc) = 0.045 against 0.093
    (factor 2 low). So the frames alone do not give the CKM at leading order; the event's own
    amplitudes are needed at least for the heavy entries.
- Derive a complete current readout or unitary completion; a nontrivial raw directed J is not an isometry (`EventTransfer.raw_isometry_iff`, `forward_completion`).
- Admit the current between catalogue modes and derive its label-change operator (`FlavourCurrent.charged_in_mass_basis`, `WeakCurrentBridge.modelCurrent_eq_PL`).
- Derive the companion update and directed firing amplitude for the in-cycle word (`InCycleEvent.selected_encode`, `companion_decodes`); the record's preparation is derived up to the carry (PMAction `RayPersistence`: one eigenspace per persisting record, PMAction TODO, Admission (a)).
- Derive the forward-composition input (`EventTransfer.forward_corner`). The data select it: with the
  PM amplitudes, `w = 0` fits |Vub| and |Vtd|, the exponential `w = ½` is `+4σ` and `−19σ`, `w = 1`
  swaps them (`EventTransfer` docs). So inside one event the refresh's own (class-`0`) change comes
  first; derive that order from the refresh; the aperture is now Closure plus PM-4 (`HalfTurnAperture.in_cycle_share`).
- Derive the physical sector frames before interpreting J or comparing at U = I (`ReferenceSelection.invariant_cost_tie`, `NativeMassBasis.diagonalizes_link`). The sector energies are FC's rows; what is open is the frame (the record basis the current acts in).
- Identify the wire's three coordinates (the Economy light operator, `OtherWallFlipEvent`/`CyclicSeesaw`) with the generation keys (`PMSubstrate.Generation`); the record side is done (KA `RecordLabels`: records carry a generation label that every on-site operator keeps). This is part of the frame item below.
- **The wire carries only mixing.** Its diagonal weights are FC's rows (`tools/wire_tier_check.py`); its slot 0 is a zero mode lifted by FC's tier-0 unit. Cheap test (2026-12-06): the same wire in both sectors with FC's ratios on the diagonal (down `b/s = 54.03`, up `t/c` about 136 as a hint) gives `|V|` near the identity: `|Vus| = 0`, `|Vcb| = 0.0065` against `0.041`, `|Vub| = 0.0054` against `0.0038`. The diagonal weights do not make the mixing; it has to come from what differs between the sectors: the lift of slot 0 (the zero mode) and the sector's own wire (`kappa_O`, orientation, the coherent reading). Open: derive those per sector.
- **GST check with FC's rows.** FC gives sqrt(md/ms) = 0.2238 and sqrt(mu/mc) = 0.0445; the form
  |Vus| = |sqrt(md/ms) - e^{i phi} sqrt(mu/mc)| matches `CKM.s12` = pi/14 at phi = 85.1 degrees.
  Derive phi (the relative phase of the two sectors' light mixings) from the wire, or show the form
  does not apply. Data point: the CKM triangle's own alpha = 180 - beta - gamma = 89.5 degrees
  (`TriangleAngles.sin2β_bounds`, `TriangleGamma.gamma_degrees`) gives |Vus| = 0.2278, 1.5 % above
  `CKM.s12`; the leading form is not exact at that level. The retired route (`TextureZeroReadout`, up rotation zero) gave ms/md = 19.196.

## 5. The charged current as a record transition

- The Map of a generation-changing current is now `G ^ n` (`PMHadrons.EventPassages.event_probability`,
  `n` the records the event moves: `G²` for a coloured constituent, `G` for a lepton). The record
  overlap `K` of PM-4 below must equal it; state the Decay channel's Map as `G ^ n` and check the
  muon and tau channels (`n = 1`, Map `1` for same-generation) against `TauLeptonic`.

- **The charged current is a transition between records; its Map is the open piece.** A decay is a six-pillar channel (`PersistenceMechanics.Decay.DecayChannel`; the muon is `MuonDecay.muonChannel`, whose rate is the full width) and the handoff weight is a channel's share of the total rate (`MuonTransition.handoffWeight`). A same-generation lepton current has Map `1` (lepton universality; `TauLeptonic` tests it). A generation-changing current needs its Map: the overlap of source and target records, PM-4's mismatch `K` (`2_ie_dynamics.tex`: `D = c K f`), under one of PM-4's three transfer types (`PersistenceMechanics.InformationTransfer.TransferMode`: boundary leak, capacity promotion, coordinate jump; |Vus|, |Vcb|, |Vub|). The records are in place (FC `RowRecord`); the quark records wait on FC's colour rows (ratios at one scale).
- Justify reference-cost invariance and uniqueness on the actual clock/reference background, plus the physical PMNS row/column map (the family order is now supplied by PMFermionConstants `MassHop.ladder_order`: index 1 first, 0 second, 2 third; check the mu-tau balance of indices 0 and 2 against it) (`ReferenceFlavour.reference_omitted_pair_balance`; `ExchangeConventions.reference_not_raw_clock_orbit`).
- Derive a positive required transfer workload and identify the operational price with the native action; balance alone does not fix the amount (`TransferWorkLaw.zero_weight_minimum`, `policyOf_balanced`).

## 6. Outlets and comparison forms

- The reactor and the dressing share one outlet law (`PMNSGeometry.reactor_event_outlets`, from
  `DressingEvent.event_law_spatial`). The shared premise: a transfer out of the three-generation
  block is a registered event. Derive it once (it is also the VEV's, `PMConstants.VevEvent`).
- Derive the common outlet scalar on the admitted quark channels and its muon calibration (`DressingInheritance.calibrated_contact_deficit`); the spectral/chiral scales come from the selected PMAction generator.
- Identify which comparison formulas equal native outputs before treating CKM, Wolfenstein or PMNS rows as physical predictions (`FlavourInvariants`, `Values`).

## 7. Downstream needs

- Bound the glue (generation-changing) amplitudes once the native event exists (from EP:
  `FootprintNoGo.generation_preserved_iff`); Decay needs the bound before inferring long lifetimes.
- Derive μ → eγ suppression from the native current, mixing and loop kernel (the muon is a composite of five lines, FC `RowRecord.muonComposite`; its decay shape is `CompositeTransition`); [EP labels permit it](../PMElementaryParticles/OVERVIEW.md#label-selection-rules), while `CatalogueSelection.radiative_template` supplies no amplitude or suppression.
