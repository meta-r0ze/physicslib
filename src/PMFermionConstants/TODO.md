# PMFermionConstants — open work

Rows and their status are in [OVERVIEW](OVERVIEW.md) ("Rows"). The lepton rows have no `model`
premise left (`BoundaryHolonomyOwnsPath` is a cited reading; SCOPE, Tier Ladder named premises).

## `model` premises (`CoefficientPremises.workList`)

- **t row (budget level).** `ReserveMarginIdentification`, `ZeroReserveIdentification`
  (`LeadingSlots`, `Corrections`). No canonical row uses them; the zero reserve is excluded by the
  data (t row below).

## Rows

- **u and d rows (tier 0).** Template rows (`row_u`, `row_d`, `downRow`; derivation in
  `LightPair`; e8p rows `ms_over_mud`, `mu_over_md`, `ms_over_md`). Open only: the stream map
  (`LightPair.runStreams`: a closing time orientation runs a boundary stream) is a definition over
  any bijection. Composite checks (kaon residuals, nucleon `-1/D`) are Hadrons items. The PMFlavor
  texture route (ms/md 19.196) is retired: it set the up rotation to zero (PMFlavor OVERVIEW).
- **t row (zoom-out 2026-12-08).** The t row is the only row at the budget level:
  `m_t = y v/√2`, with `v` the E8 VEV and `y` the interface's transmission amplitude
  (`MassInterface.coupling_bounds`: `y = 1` iff the interface is matched, `y² = T`, the transmitted
  power share, Rule 3). It is read on shell because colour never reads the t (`TopReading`, with
  the E8 width from Decay `TopWidth`). The open number is the reserve `1 − y²`.
  * **Where the `y = 1` premise comes from.** `ZeroReserveIdentification`, and behind it the named
    B-only reservation policy `ColourRecord.reserved`: a record that colour does not retain
    reserves no cell. For the t that gives `v/√2 = 174.10 GeV`, more than `5σ` above 172.57(29)
    (e8p `TopReserve.zero_reserve_excluded`). The policy's other value (`retained = true`, one
    reference cell, `y² = 171/172`) gives 173.59 GeV, +3.5 sigma. Both settings of the B reservation
    are excluded, so the t's reserve does not come from the B reservation at all.
  * **Not an impedance mismatch.** Rule 3 (`PersistenceMechanics.ImpedanceMatching`) gives
    `r² = ((Z_l − Z_s)/(Z_l + Z_s))²`; a reserve of `0.0175` needs `Z_l/Z_s = 1.30` (or its inverse),
    no E8 ratio near it, and a lossy (decaying) load changes `r²` only at order `(Γ/m)²`. Both
    candidates below are partitions of the transmitted power, not impedance ratios.
  * **Data.** PDG 172.57(29); ATLAS + CMS combination 172.52(33); single-channel results to 172.95(53).
    These are direct (Monte Carlo) masses; their relation to the pole mass is debated at about
    0.5 GeV. The reserve is `0.0175(34)` from the PDG value alone; with the pole ambiguity it is
    known to about `±0.007`.
  * **Outside work.** `y_t ≈ 1` is long noted: the infrared quasi-fixed point (Pendleton-Ross, Hill
    1981) pulls `y_t` toward order one; multiple-point criticality (Froggatt-Nielsen 1996)
    predicted 173(5) GeV; asymptotic-safety arguments give about 171 GeV. None derives the
    percent-level reserve.
  * **Candidates (each fits; none derived).**
    - *Unread colour cells*: the three colour-label cells of the `D × Δ = 172` grid are not
      transmitted because colour never reads the t (read colour rows hold one reference cell,
      payload 171/172, `ColourRecord.payload_fraction`). `y² = 169/172`: 172.578 GeV, +0.03 sigma
      (e8p `TopReserve.three_cells_fit`). Written in E8 terms (`TopReserve`): a colour read takes one tick
      (`TopReading`), uses one cell per direction at that tick, and its events are the `D − 1`
      spatial cells (the time direction carries none, the event law the dressing and reactor
      use), so the reserve is `(D − 1)/(D Δ) = 3/172`. The reflection is now a ledger
      theorem (`TopReserve.top_reflects_three`: even load, a cell allocated to an event passes
      load only when the event fires, Rule 3 keeps every load). Left: adopt it as the t row
      (replace `ZeroReserveIdentification` with the cell ledger and give e8p a t-row value). Integer cell counts `k = 2` (+0.9 sigma) and `k = 4` (-1.7 sigma) are the neighbours.
    - *Decay reserve*: the reserve is the power the record spends on its own open decay channel,
      `2Γ/m`. With the E8 width (`TopWidth`, about 1.5 GeV at the budget mass) it is
      `f/(16π) = 0.0176` (`f = (1 − g²/2)²(1 + g²)`), giving 172.565 GeV, -0.02 sigma. Uses the
      same fact that makes the t special (it decays before colour reads it). Needs: the Rule 3
      ledger with an open channel, and why the cycle is `2/m`; the substrate rules it out: its
      clock is the tick, and over one tick the t's decay is `Γ/Δ ≈ 70` (`TopReading`), not a small
      share; `2/m` is the record's Compton period, which is no substrate object. Neither reading can be tested against the other: they differ by 13 MeV in the mass.
    - *One coupling event*, `y = 1 − α`: 172.83 GeV, +0.9 sigma. Excluded: reflected power `α`,
      `y = √(1 − α)`, 173.47 GeV, +3.1 sigma.
    The two leading candidates differ by 0.7 % in the reserve; the data cannot separate them, and
    a mechanism must. Each predicts nothing else (only the t is at the budget level and unread).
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
  `PMSubstrate.tollTerm` = 1.19e-5, is the same size as the gap; that is a reading to test against
  KA's open primitive registration, not a fit).
