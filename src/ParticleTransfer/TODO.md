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
| lepton 12, sin2 theta12 | omitted chart jump | pi/10 | named whole-jump share |
| lepton 13, sin2 theta13 | omitted chart promotion | 3/Z | named parallel one-leg weights |
| lepton 23, sin2 theta23 | omitted chart conduction | 1/2 + pi/42 | named basin strain |

Everything else the library exports is exact algebra on these seven (`CKM.ckm`, `Wolfenstein`,
`WolfensteinBar`, `TriangleAngles`, `TriangleGamma`; the PMNS phase uses the sum rule in
`ReferenceFlavor` and a supplied branch). An exported value has the worst status of the rows it reads.

## The channel: all nine transfers

Settled (OVERVIEW, "The nine transfers"; SCOPE, Named premises): every transfer is a route sum;
the order conduction → jump → promotion follows from reading V_ub as the isolated series jump and
gives `CKM.ckm` exactly; the removal is booked at the bare event (the final-path booking would give
δ = 67.73° instead of 67.10°); the outlet records are registered events on distinct axes, so the
visible Gram is (515/516)·I; the in-block transfer is coherent by the same event premise.

- **Promotion read locally or at the output.** `CKM.ckm` sets b = p/H; a local reading gives
  V_cb = Hp (H = c13, a 10⁻⁵ effect). Named booking premise; settle only if a value needs it.

## Conduction (quark 12)

- Establish the quark amplitude reading of the equal share across the
  6 and 8 carrier orbits. Distinguish it from the lepton probability
  reading without introducing path records inside the coherent block.

## Promotion (23)

- **The aperture.** Derive the unit aperture width and the ownership of the covering saving for
  the one-cell envelope (`PromotionPath.vcb_eq`). Use the packet-and-return template
  (ParticleAction `Transfer.ActiveAddress`, `Transfer.FirstTransfer`).

## Jump (13)

- **The series path.** Derive the unit-width boundary and the series transport for the jump
  (`VubSeriesPath`, `KronSeries`).

## Leptons

- **Chart and order.** Establish the one-leg identification for the three
  13 contributions at the packet interface. Determine whether the bare 13
  output is compulsory across the admitted passage orders.
- **12.** Establish the common half-turn aperture for the entire jump
  across the two carrier orbits and its probability reading.
- **23.** Identify the serviced channels and the source of the signed
  basin strain in the two local strengths.
- **Phase.** Establish a selective balance of column two and a physical
  orientation for its imaginary part. A cyclic chart change preserves
  incidence orientation.
- **Neutral labels.** Supply the independent rest operator, its ordering
  and projectors (ParticleConstants, "Neutrino rows"). Identify a reader
  independent of diagonal charged-output pricing.

## Flavor readout and conventions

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
