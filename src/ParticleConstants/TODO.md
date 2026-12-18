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
  **3+6 next.** Derive the tolerance and attainable gain for each active record. Inputs
  from completed 1+2 under the per-tick internal reading and one positive turn per period
  (`NeutralRows.internal_readings`, `relative_steps`, `neutral_map`, `clock_character`,
  `reference_no_map_bill`) are signed steps 0, −1, −3 and phases 2πr/43. The reference
  has zero comparison bill. For ν₂ and ν₃ persistence requires positive Map gain with
  gain × tolerance at least 1/43 and 3/43 turns respectively. These are bounds, not
  saturation or a mass law. Reference repair alone does not select the internal reading
  (`ClockSites.gauge_stream_repair`), and elapsed time alone does not fix winding.
  Leave handoff depth and share to 4+5.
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
  Hint only: the measured ratio ≈ 5.82 needs c₃/c₂ ≈ 0.656, near 2/3. Open: derive the share c per
  generation (what the reference's per-tick correction capacity is divided over), and n.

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
