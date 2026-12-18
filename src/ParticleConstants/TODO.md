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
  1+2 (in progress). The comparison is forced by the neutral record's own persistence, not by the
  reference's maintenance: its internal clock reading differs from the reference's by −1 (ν₂) and
  −3 (ν₃), 0 for ν₁ (offsets 0, U, U + clockInternal, commit 3a656811). A clock reading is an
  advance per tick (the library's use in `MassHop` hop readings and `MassCurrency.energy_events`),
  so the relative reading is a drift against the parent clock; `PillarNecessity.map_necessary`
  then forces Map, and the gain bound (`map_gain_covers`, drift ≤ gain × tolerance) sets its size.
  ν₁ has no drift, hence no Map cost. Protocol: the character is forced, not chosen. One tick
  advances the clock by one (`Clock.clock_period`), and one period is one turn (one electron time
  unit, `ClockScale.recordTick_period`), so residue r is r/43 of a turn: the fundamental character.
  Watch: the drift itself is electron-scale; the mass is the cost of correcting it, so the α^n and
  share in 4+5 carry the suppression. With drift ∝ |r| and everything else common the ratio is 3,
  so 3 or 4 must differ between ν₂ and ν₃.

  Exclude **reference maintenance alone** as the source of a separate internal clock bill.
  `RegulatoryLabels.restores_iff` covers channel, wire and boundary deviations. The unconditional
  swap restores arbitrary live doublets and exports the displacement (`ClockSites.gauge_stream_repair`,
  `RecordSupply.disturbance_exported`) without reading either projection in `SilentFrame.frame_split`
  or `clock_split`. The doubled internal offsets 0, U, U + clockInternal read 0, −1, −3, but
  using them would require an independently compulsory packet comparison and a character selection.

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
