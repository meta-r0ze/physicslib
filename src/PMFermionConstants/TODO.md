# PMFermionConstants — open work

Rows and their status are in [OVERVIEW](OVERVIEW.md) ("Rows"). The lepton rows have no `model`
premise left (`BoundaryHolonomyOwnsPath` is a cited reading; SCOPE, Tier Ladder named premises).

## `model` premises (`CoefficientPremises.workList`)

- **t row (budget level).** `ReserveMarginIdentification`, `ZeroReserveIdentification`
  (`LeadingSlots`, `Corrections`). No canonical row uses them. The t row's correction needs the E8
  width at the budget level (the Standard Model width law is deleted).

## Rows

- **u and d rows (tier 0).** Candidate in `LightPair` under two readings, both still to prove.
  Data in s-row units (s = 171.029): ms/mud = 27.23(10) (FLAG 2024, isospin-symmetric, sharp) gives
  u + d = 12.562(46); mu/md is scheme-dependent through QED (BMW 0.485(19), MILC about 0.458, FLAG
  0.465(24)). Lattice: d's two time steps (t+, t-) both close every branch, u's only one
  (`MassHop.rest_on_time_steps`). Excluded: d = D (u + d = 8) and d = 2D (u + d = 12, ms/mud 28.50).
  * `CoveringAtRest` (the sign): the covering phase of a sphere is booked once, by the record that
    covers it. An owner holds it and saves it on a closing branch (mu `-pi chi`, tau none); a moving
    colour record carries it in its line (s, c, b none); a record at rest covering a boundary it does
    not own books it as provision. The composites own the boundary (Hadrons `no_flux_admissible`,
    `ColourSinglet`), a lone colour record does not (EP `coloured_support_unbounded`). So the pair
    holds `2 pi chi` (`CorrectionsII.spherical_phase`, `GaussBonnet`): ms/mud = 27.220
    (`s_over_mud`). No existing row changes. In place: the composite-level pricing
    (`CorrectionsII.SplitPricing`, `split_merges`: merged it is `DynamicalPricing`), the two
    spin-half covers (`LightPair.two_spin_half_covers`), the split (`pair_split`) and the nucleon's
    `-pi D` (Hadrons `NucleonBase.base_residual_pair_covering`). Left: the nucleon instance. It
    reduces to two readings: only the path owner saves (`BoundaryHolonomyOwnsPath`, already a cited
    definition) and the record whose state accrues a holonomy includes it (new). A colour part owns
    no path (EP `coloured_support_unbounded`); the nucleon owns its sphere (`no_flux_admissible`).
  * `ClosureByDown` (the split): closing a sphere takes chi full turns; d has chi = 2 closing time
    orientations, u one, so d closes it; u keeps its cone D (`row_u`) and the closure is booked once:
    d = 2 pi chi - D, mu/md = 1/(pi - 1) = 0.4669 (`u_over_d`), ms/md = 19.965 (`s_over_d`; 19.89(48)),
    Q = 22.6 (eta -> 3 pi: 22.3(8)). Alternative 1 : 2 by orientations gives 0.5. PM-3's hypercharge
    table types u_R as manifold (D) and d_R as reflection (chi), as this reading does. Proved from the
    lattice (2026-12-08): d closes on both time orientations, u on one (`MassHop.closing_orientations`),
    so d runs every boundary stream and u one stream inside d's (`LightPair.down_runs_every_stream`);
    each run stream turns `2 pi` per double cover, so d's streams carry the closure `2 pi chi`
    (`down_streams_close`). u's part is booked once by `BoundaryHolonomyOwnsPath` (cited). Left: only
    the stream map itself (closing time orientation = run boundary stream), stated as a definition
    (`runStreams`, any bijection).
  * Composite side (review 2026-12-07): the nucleon base is `Delta^2 - pi D - 1/D` (Hadrons
    `NucleonBase.base_eq_causalCone`), and `pi D = 2 pi chi` (D = 2 chi): the same 4 pi, subtracted,
    in the same event units as the rows. Its `-pi D` is still an unexplained residual
    (`baseFootprint`). Candidate: the covering is booked once; the nucleon does not hold its boundary
    covering because its light pair does (+2 pi chi), so the record-level sign problem becomes a
    transfer between composite and parts. The pion ledger (`pion0 = 2 alpha^-1 - chi sigma +
    1/(nu - chi)`) has no pi term, and K+ has `+D pi` where K0 has `-chi pi/(nu - chi)`: both still to
    check against this reading. A record-level rule fails: `covering_requires_two` lets no colour record
    hold a cover, and owner-and-closing cancelling for the electron contradicts the muon's `-pi chi`.
  PMFlavor's texture route gives d = 8.91 (`PMFlavor.Values.msOverMd_bounds`, conditional on
  `DownSectorCarriesCabibbo`); against this candidate it is 4 % high. e8p: add `ms_over_mu`,
  `ms_over_mud`, `mu_over_md` once sourced FLAG references are in `Experimental`.
- **t row.** Read on shell (`TopReading`; width bound Decay `TopWidth.top_width_bound`). At budget
  level, y = 1 gives 174.10 GeV against 172.57(29): a 0.9% (about 3000 event) reserve is open
  (`ZeroReserveIdentification`).
- **The muon at -2.3 sigma.** The row is 206.76827225 against 206.7682827(46) (CODATA 2022), about
  1.05(46)e-5 low. The existing small terms are the wrong size (Margin 5.8e-7; one more leg 7.4e-3);
  carried legs do not apply. No principled term of this size yet; do not fit.
