# ParticleTransfer — open work

What a transfer is, the nine transfers and the routes: [OVERVIEW](OVERVIEW.md). Work is organised
by transfer and route. The Flavor readout (CKM, PMNS) and its conventions come last.

## Status of the route amplitudes

| Entry | Route (quarks: active chart) | Form | Status |
|---|---|---|---|
| quark 12, abs Vus | Conduction: in-cycle share over 14 channels | pi/14 | cited readings (Closure; interface-limited conduction, `HalfTurnAperture`), +0.2 sigma |
| quark 23, abs Vcb | Promotion: one-cell envelope over a leg with the covering saved (`PromotionPath`) | (pi + chi)/(Z - D pi) | lead; rests on ParticleAction adjacency and the one-cell aperture, +0.2 sigma |
| quark 13, abs Vub | Jump: two node legs and the boundary in series | 1/(2Z + pi) | path form; rests on ParticleAction adjacency, -1.1 sigma |
| quark phase, delta | Interference at the removal corner (`EventTransfer.removal_corner`) | arccos(s13/(s12 abs Vcb)) | derived up to its sign, gamma +0.3 sigma |
| lepton 12, sin2 theta12 | share over 10 channels; route open (below) | pi/10 | cited readings, +0.8 sigma |
| lepton 13, sin2 theta13 | three spatial outlets in parallel | 3/Z | event law (shared with the dressing), -0.1 sigma |
| lepton 23, sin2 theta23 | balance plus a share | 1/2 + pi/42 | supplied, +1.2 sigma (IC19; the IC24 octant is the other side) |

Everything else the library exports is exact algebra on these seven (`CKM.ckm`, `Wolfenstein`,
`WolfensteinBar`, `TriangleAngles`, `TriangleGamma`; the PMNS phase is the sum rule in
`ReferenceFlavor`). An exported value has the worst status of the rows it reads.

## The channel: all nine transfers

Settled (OVERVIEW, "The nine transfers"; SCOPE, Named premises): every transfer is a route sum;
the order conduction → jump → promotion follows from reading V_ub as the isolated series jump and
gives `CKM.ckm` exactly; the removal is booked at the bare event (the final-path booking would give
δ = 67.73° instead of 67.10°); the outlet records are registered events on distinct axes, so the
visible Gram is (515/516)·I; the in-block transfer is coherent by the same event premise.

- **Promotion read locally or at the output.** `CKM.ckm` sets b = p/H; a local reading gives
  V_cb = Hp (H = c13, a 10⁻⁵ effect). Named booking premise; settle only if a value needs it.

## Conduction (12)

- **Amplitude for quarks, probability for leptons.** s12 = π/14 rests on two cited readings
  (`HalfTurnAperture`: Closure's equal share; interface-limited conduction carries π). Open: why a
  quark in-cycle share reads as an amplitude and a lepton one as a probability (`ConductionRule`).
  Closure, not the lattice symmetry, gives the equal share: the lepton-axis stabilizer has two
  orbits on the 14 quark channels, sizes 6 and 8.
  Lead (2026-12-15): read the split by registration. A route that leaves no registered record
  (the coherent in-block transfer, SCOPE) gives an amplitude; a passage that registers (the
  reference's own passage on the lepton axis, Landauer) gives a probability. Test it against the
  lepton 12 route (Leptons, below), which this reading needs to be a registering passage.

## Promotion (23)

- **The aperture.** Derive the unit aperture width and the ownership of the covering saving for
  the one-cell envelope (`PromotionPath.vcb_eq`). Use the packet-and-return template
  (ParticleAction `Transfer.ActiveAddress`, `Transfer.FirstTransfer`).

## Jump (13)

- **The series path.** Derive the unit-width boundary and the series transport for the jump
  (`VubSeriesPath`, `KronSeries`).

## Leptons

- **Neutrino rows first.** Obtain a split neutral rest operator and its
  projectors from ParticleConstants ("Neutrino rows"). Distinguish a
  generation-dependent rest term from the kinetic exchange of NeutralAxial.
  A common zero block leaves all neutral bases equivalent. A single exact
  zero permits a resolved PMNS frame if the other two masses are positive
  and distinct and the relative projectors are supplied.
- **Lepton routes.** Quarks read the active chart; the frame check reads leptons on the omitted
  chart, one cyclic step apart (`Transfer.ActiveAddress`). On the omitted chart: 23 is in-cycle
  (balanced, about 1/2), 12 is the other wall (a share, pi/10, where the neutrino has no copy), 13
  the reference wall (one leg per outlet, 3/Z). The status table still calls lepton 12 an in-cycle
  share: settle which. Explain the quark/lepton difference from their local protocols.
- **The lepton 23 balance.** The entry is a balance, not a path: maximal 1/2 = 1/chi
  (`PMNSGeometry.bareBisection`) plus a share pi/42. The observable mu–tau asymmetry is
  2 sin2 theta23 − 1 = pi/21 (`Transfer.Theta23Wall.asym_is_theta23`), a half-turn over 21 = nu +
  sigma channels. The balance needs a cost invariant under the reference-omitted exchange
  (`ReferenceFlavor.reference_omitted_pair_balance`); that exchange swaps a 2-leg and a 1-leg class
  (`TransferGraph.reference_omitted_exchange_flips_wall`), so a wall-seeing probe is not invariant
  and a wall-blind one is (`TransferGraph.three_types`, `two_types_blind`). Test whether the PMNS
  readout is wall-blind; derive which channels a 23 transfer uses (`LeptonAction.share_iff`).
- **The lepton phase.** Derive a phase-sensitive event law with an oriented reference.
  `LeptonAction.removal_excluded` rules out the quark removal equation for the three lepton
  magnitudes, even after permuting them.

## Flavor readout and conventions

- **CP sign.** The sign of J is the wall-naming convention (`LinkFlux.flux_swapped`). Lead: the
  reference-omitted exchange reverses incidence orientation
  (`LinkFlux.reference_omitted_exchange_reverses_orientation`); if the lepton frame is the exchanged
  one, J_PMNS has the opposite sign to J_CKM, as the data prefer. Test once the lepton route map is
  fixed.
- **Undressed muon calibration.** The common outlet scalar on the quark channels follows from
  Closure (`DressingInheritance.closure_contact_deficit`); why the muon strength carries no outlet
  factor (`refresh_along_own_axis`) still needs a transverse-response or outlet law.

## Admission

- The event is an admitted transition with Born branch weights (`FlavorTransition`). Coherence of
  the in-block part is settled (SCOPE); label-state admission is a named premise
  (ParticleSubstrate TODO).

## Downstream needs

- Derive the small glue flag or a bound on the complex diagonal deficit from the admitted local
  update; bound the generation-changing amplitudes (ParticleAction
  `FootprintNoGo.generation_preserved_iff`). Decay needs the bound before inferring long lifetimes.
- Derive mu → e gamma suppression from the current, the transfers and a loop kernel
  (ParticleConstants `RowRecord.muonComposite`, `CompositeTransition`).

## Ownership split (audit only)

- Resolve the nine complete-partition boundary edges in tools/flavor_split_report.md: separate
  rate/flux wrappers from AllRootRestoration and TransferWorkLaw's Action core, and split the root
  facade's Action and Transitions exports. The audit predates the ParticleTransfer rename and the
  retirement of four probe modules; rerun tools/flavor_split_audit.py before the next move wave.
