# ParticleConstants — open work

Rows and their status are in [OVERVIEW](OVERVIEW.md) ("Rows"). The lepton rows have no `model`
premise left (`BoundaryHolonomyOwnsPath` is a cited reading; SCOPE, Tier Ladder named premises).

## Rows

- **e row on the automaton.** `RowRecord.serial_unit_iff`: the exact serial tick consumes row_e's
  price iff its occupied rest eigenphase is 1/Δ. Determine whether the substrate-selected serial coin
  at zero momentum has such an eigenray with a coherent two-component Protocol. This is the electron
  identification (SCOPE "Physical calibration of the event to the observed electron", an outside
  comparison); check against `TypedModes.charged_lepton_currency_tension` before working it.

- **Neutrino rows.** Derive the Neutral rest comparison kernel (SCOPE) on the active packet
  against the maintained reference. Identify the compulsory local flag, its required handoffs
  and its share of the unit-period capacity. It must distinguish the records beyond the common
  clock-only billing excluded by `NeutralRows.clock_only_tie` and `clock_only_excess`.
  Evaluate ν₃ and ν₂ in electron units and determine the gaps and neutral projectors.

  Decomposition (2026-12-18): the kernel is a six-pillar set for the non-reference neutral record.
  1 Map (drift), 2 Protocol (clock character), 3 Margin (tolerance), 4 Toll (handoff depth n),
  5 Capacity (share c), 6 Governor (gain bound). Work in pairs: 1+2, then 3+6, then 4+5.
  Inputs from 1+2 under the per-tick internal reading and one positive turn per period
  (`NeutralRows.internal_readings`, `relative_steps`, `neutral_map`, `clock_character`,
  `reference_no_map_bill`) are signed steps 0, −1, −3 and phases 2πr/43. Reference repair
  alone does not select the internal reading, and elapsed time alone does not fix winding.
  System zoom-out (assembly). In `RowTemplate.row` every term except the Protocol savings is read
  at the interface (right partner): provision and Margin(P) (A-side ladder), reference credit,
  Toll legs, carried legs and the Governor suppression (owned boundary, open hops). With νR locked
  (`LockedChannel`, `neutrino_link_unread`) those terms have no neutral counterpart, and the row has
  no Map term (the electron reads its phase without a second Map charge). So the neutral mass is
  not the charged template with new switches; it is the cost of the Map correction alone.
  3+6 collapse. The model caps map gain at one (`PillarNecessity.Model.mapGain_le_one`), so
  `drift_le_gain_bound` gives tolerance ≥ drift = |r|/43. Economy keeps the least held tolerance
  (CoefficientPremises "MinimalHeld"), so tolerance = |r|/43 with full correction every tick.
  Governor bounds feedback, not the bill, and drops out. What remains is 4+5: the per-tick
  comparison bill c α^n (1 − cos θ)/2 at θ = 2π|r|/43 (`comparison_bill`). With c and n common,
  m₃/m₂ = sin²(3π/43)/sin²(π/43) ≈ 8.87 (a linear cost would give 3). So the open content is
  exactly c and n per generation.
  4+5 first pass. Cadence: viability holds at every tick (`PillarNecessity.Persists`, `viable_at`),
  and the record's coordinate is a lifted angle with a periodic viable set
  (`UncorrectedWander`), so a drift of r/43 turn per tick crosses any excluded arc within a refresh.
  The integer winding over a full refresh does not discharge it; correction is per tick. The
  return branches cannot carry a per-tick correction for ν₃ (every branch is long; returns land at
  42 or 43, `third_return_profile`), and ν₂'s closing branch exists in only four packets. So both
  corrections use the reference's per-tick route, with a common n. Then m₃/m₂ = (c₃/c₂) × 8.87.
  **5 — Competing correction claims.** Identify which simultaneous requests consume a
  common unit of reference capacity and how many belong to each generation. Closure
  (`HandoffAdmittance.closure_one_price`) equalizes interchangeable claims. Both inventories
  have eight packets with four hops each. Even unequal subdivisions of a fixed generation
  total leave its bill unchanged (`NeutralRows.packet_bill`). Extra return visits do not
  identify per-tick competitors. Equal totals would give a ratio of 8.87257.
  **4 — Compulsory through layers.** Identify the through events between the active packet
  and the coupling site in each direction. The local swap reflects and exports the incoming
  record (`ClockSites.gauge_stream_repair`, `OpenReferenceFlow.exchange_reflects`).
  It supplies no extra through factor. Equal transmission on two integer-depth legs
  implies an even total (`NeutralRows.reciprocal_depth`). Neither reciprocity nor the
  distance to the site follows from the common cadence. A full clock loop would require
  at least 43 handoffs (`DepthEvents.closed_loop_handoffs`).

  Capacity zoom-out (2026-12-18). The reference's capacity per refresh is the fixed refresh:
  43 slots, 32 channel services, 11 idle slots that are not residual opportunities
  (ParticleSubstrate `SubstrateSchedule.refresh_counts`, `remaining_card`). The reference books
  the two lepton-axis signs in each sector (`VectorChart.least_hop_support`), leaving 2·(6+8)
  services. Each sector services two of the three glue classes, which is exactly one generation's
  class pair (`class_card`, `GenerationEncoding.occupiedClasses`), with the omitted class o(s) free
  (`choice_count`: 9 choices). So competing correction claims have a structure: a generation's
  correction can use the residual services in the classes it shares with the serviced pairs, and
  those classes carry 6 or 8 residual services depending on the reference booking. That is a real
  asymmetry between ν₂ and ν₃. But it depends on o, an open ParticleSubstrate freedom. Cheap test:
  if both sectors serve the reference's pair, the shared residuals are 12 and 16, so c₃/c₂ is 3/4
  or 4/3 (m₃/m₂ ≈ 6.65 or 11.8); neither the choice nor the class identification is derived.
  o is not free once the reference is booked. A vector chart needs class 0 serviced in each sector
  (`SubstrateSchedule.VectorChart.vectorClass`, `exists_chart`: o(s) ≠ 0). So a sector serves
  {0,1} (the clock generation's pair, o(s) = 2) or {0,2} (the third's, o(s) = 1), never the
  reference's {1,2}; the 12-versus-16 cheap test above used an impossible choice. The reference
  exchange swaps omitted classes 1 and 2, i.e. clock and third, and fixes the reference
  (`ExchangeConventions.referenceOmittedExchange`). A refresh fixed by the reference alone is
  invariant under it up to sector relabelling, which leaves one sector on each pair. Then each
  generation has the same residual in reach (14 in its own sector, 6 in the other's class 0), so
  c₃ = c₂ and m₃/m₂ = 8.87, Δm²₃₁/Δm²₂₁ ≈ 78.7 against ≈ 33.8 measured (hint). Per the review rule,
  a mismatch this size after so much else matched means a step is wrong or unconstrained. Suspects,
  in order: the flag form (1 − cos θ)/2 for a per-tick correction (a linear cost gives 3, ratio 9),
  the per-tick cadence for ν₂ (its closing branch), and the common n. Review these before pricing.
  Review, suspect 1 (2026-12-18): the assembly used the wrong cost form. The library prices a Map
  correction linearly: `MinimumMargin.correctionCost price (optimalGain W R)` with optimal gain W/R
  (`SectorMargin.refresh_cost_eq`: τ·price·W/R). `comparison_bill` prices a read at phase θ, a
  different object. Margin also reopens: the existing rest record holds tolerance π, the principal
  branch the flag readout tells apart (E8Action `RestExecution`, `ModeRecord.principal_range`),
  not tolerance = drift; the MinimalHeld collapse above conflicts with that convention. With the
  linear cost, tolerance π and equal shares, m₃/m₂ = 3 (Δm² ratio 9, hint ≈ 33.8), now off the other
  way. Candidate, not derived: the clock generation's closing branch (four of eight neutral
  packets, along t+) discharging the correction within the tick, as the muon's closing branch
  saves its holonomy (`MassHop.loop_within_refresh`). Half of ν₂'s packets free gives m₃/m₂ = 6,
  Δm² ratio 36. Needs: that a closing branch discharges a neutral Map correction (against
  `clock_only_excess`, which charged the tick-0 visit), and equal packet weights. Several models have
  now been tried here, so treat this match as weak until (a) is derived.
  Pillar audit (2026-12-18). The decomposition above mislabelled three pieces. A neutral mass is a
  row, so the pillars must be the ones `RowTemplate.row` prices (one canonical row), not the
  `PillarNecessity` necessity model, whose Margin is site viability and whose Toll is a duration
  floor. Corrected map:
  | Piece | Was | Is (row term) | Neutral content |
  | drift r/43 and its character | Map + Protocol | Map: the held reference phase and its drift (`RestExecution` Map row) | 0, −1, −3; fundamental character |
  | tolerance and the correction cost | Margin (tolerance = drift) | Margin: `SectorMargin.refreshCost` = τ·price·W/R, the row's `margin P` | W = drift, R = π (`ModeRecord.principal_range`) |
  | map gain ≤ 1 | Governor | part of Map (`Model.mapGain_le_one`) | gain W/R ≤ 1 |
  | Governor | gain bound | Governor: unitary feedback, gain 1 (`UnitaryPillars.feedback_governor`) and the carried suppression term | drops out of the neutral bill |
  | handoffs | Toll (α^n) | Toll legs: legs·α/(1−α), additive (`CorrectionsII.toll_formula`) | tension: a neutral bill needs multiplicative α^n (`DepthEvents`), which the row's Toll does not supply; open |
  | share | Capacity | Capacity: held provision; share of the reference's services | equal (o fixed) |
  | closing and return structure | (unassigned) | Protocol: holonomy −πχ along a closing branch, return-coordination saving | the generation-dependent term |
  Closing branch: in the canonical row a closing branch is a Protocol saving ("Closing records drop
  their long branches and pay none"; holonomy −πχ), not a billable visit. `clock_only_excess`
  charges the tick-0 return as a visit, which is the non-canonical reading; revise it to the row's.
  The size of ν₂'s saving is open: per branch (4 of 32, ×7/8, ratio 3.43), per packet (4 of 8, ratio
  6), or Economy over packets as for tau (all four closing packets kept, full discharge, m₂ = 0,
  excluded). ν₃'s returns match charged tau's, so tau's coordination saving D applies to it too.
  Protocol zoom (2026-12-18). The canonical switches are statements over every packet
  (`RowTemplate.lepton_switches`: closing in every packet, every branch long in every packet), and
  where packets differ the row takes the Economy choice (`third_return_coordination`). For ν₂ (four
  closing packets, four without) the every-packet rule gives no closing switch and no saving; the
  Economy choice keeps the closing packets and discharges ν₂ fully (m₂ = 0, excluded). Per-packet
  weighting (ratio 6) is neither canonical rule. ν₃ matches tau and takes the saving D, which lowers
  ν₃. So no canonical Protocol reading lifts m₃/m₂ above 3. With the scale (Toll) also unresolved,
  this decomposition has ended twice at the same limit. Zoom out on the system choice: the
  decomposition treats ν₂ and ν₃ as separate records with their own rows; the alternative is that
  they are components of the lepton-doublet reference system, priced inside it.
  System zoom-out (2026-12-18). Classification: the neutral masses are none of the Tier Ladder's
  three subsystems (A ladder, B colour record, C mass interface = PM-3 System 5), which all read at
  the right partner or colour (`MassHop.neutrino_unread_by_all`). Their only scale mechanism is
  multiplicative attenuation over handoffs, which is PM-3 System 6 (Geometric Depth, Rules 1 & 2):
  E8Constants `DepthEvents` (`required_handoffs`, `one_way_from_loop`, `closed_loop_handoffs`),
  the gravity attenuation. So the neutral sector is a System-6-type reading, not a System-5 row,
  which is why the row's additive Toll legs could not supply α^n.
  Candidate scale (weak until the link handoffs are shown to occur): the three neutral records form
  a closed internal loop, R_ref = L_clock, R_clock = L_third, R_third = L_ref (commit 3a656811), with
  link readings −1, −2, +3 summing to 0, so the loop returns its phase after three links, far below
  the 43-handoff clock loop (which assumes unit advance per handoff). Three handoffs give α³
  (`required_handoffs`), the hinted scale, and the loop is not an out-and-back, so the even-depth
  result (`reciprocal_depth`) does not apply to it. Open: that each link is a handoff event, and how
  the loop's weight divides between ν₂ and ν₃ (ν₁ is on the loop but repaired exactly).
  Own subsystems (2026-12-18). A charged row is one six-pillar system built from three
  subsystems, one per PM-3 nested rule (OVERVIEW "Tier Ladder": A ladder, B colour record, C mass
  interface). The neutral record has the same three rules, realized differently; this is the frame
  to work in rather than porting the charged row:
  | Subsystem | Rule | Charged | Neutral | Status |
  | Aν | 1 Capacity Partitioning | held cone at the right partner | share of residual capacity left after the charged and reference bookings, as gravity's B_res (PM-3 §6) | open: the competing claims |
  | Bν | 2 Reversible Encoding | colour record | the locked νR merges states (`LockedChannel`); the retained metadata is the internal offset and its drift (`NeutralRows.internal_readings`, `relative_steps`, `clock_character`, `neutral_map`) | done |
  | Cν | 3 Impedance Matching | mass interface (System 5) | no first-order interface; attenuated coupling over handoffs, as gravity's core-to-surface Protocol (System 6, `DepthEvents`); candidate α³ from the closed neutral loop | candidate |
  Existing kinematics (`NeutralMotion`, `NeutralAxial`) belong to the moving-record execution, not the
  price. The ratio question is Aν's: which claims share the residual capacity (PM-3 Rule 1;
  `General.Service`: cycle service shares equal cycle demand shares).
  Sketch test (2026-12-18; measured splittings with m₁ = 0 as a hint only; m₂ ≈ 1.686e-8, m₃ ≈ 9.80e-8 m_e):
  | Assembly | m₂ | m₃ | m₃/m₂ |
  | Cν·Bν linear: α³ · 2|r|/43 (gain W/R, R = π) | 1.07× | 0.55× | 3 |
  | Cν·Aν demand share: α³ · |r|/4 | 5.8× | 3.0× | 3 |
  | Cν·Aν·Bν: α³ · (|r|/4)(2|r|/43) | 0.27× | 0.41× | 9 |
  | Cν·read flag: α³ (1 − cos θ)/2 | 0.12× | 0.19× | 8.87 |
  The derived pieces alone (α³ and the linear correction of the drift) put ν₂ within 7% with no
  share at all, so the scale reading looks right. ν₃ is low by 1.8×, so Aν must give ν₃ about 1.8
  times ν₂'s claim. A demand-proportional share overshoots (factor 3). Open: Aν's rule. Do not choose
  a factor to fit; derive which claims ν₃ makes that ν₂ does not.
- **u and d rows.** Establish physical sharing of visits and parity under Common boundary clock (SCOPE). See ParticleSubstrate TODO for joint spin readout.
- **The muon (zoom-out 2026-12-08).** The row is 206.76827225. Against CODATA 2022,
  206.7682827(46), it is -2.3 sigma (1.05(46)e-5 low, 5e-8 relative). That value is not a direct
  measurement: it comes from the muonium hyperfine splitting (LAMPF 1999) through the bound-state
  QED prediction, and its 2.2e-8 uncertainty assumes the theory error CODATA quotes. Eides
  (arXiv:2510.07281, 2026) argues the theory uncertainty is about ten times larger (515 Hz against
  CODATA's 51 Hz). The direct route, the muon magnetic moment ratio (Liu et al., LAMPF 1999), gives
  206.768277(24): the row is -0.2 sigma against it (e8p now lists both). So the tension rests on
  the QED theory error, not on a measurement; MuSEUM (J-PARC) will settle it. Do not add a term.
  If MuSEUM confirms the CODATA value: the row is the only place PM is tested at 5e-8, and the
  six-pillar audit of the row is the place to look (the row books Capacity, a Rule-1 credit,
  Protocol, Toll legs and Margin; it books no registration toll, and the node's own toll pillar,
  `E8Substrate.tollTerm` = 1.19e-5, is the same size as the gap; that is a reading to test against
  ParticleSubstrate's open primitive registration, not a fit).
