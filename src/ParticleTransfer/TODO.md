# ParticleTransfer — open work

What a transfer is, the nine transfers and the routes: [OVERVIEW](OVERVIEW.md). Work is organised
by transfer and route. The Flavor readout (CKM, PMNS) and its conventions come last.

## Status of the route amplitudes

| Entry | Route (quarks: active chart) | Form | Status |
|---|---|---|---|
| quark 12, abs Vus | Conduction: in-cycle share over 14 channels | pi/14 | cited readings (Closure; interface-limited conduction at the node's one boundary; Coherent return interface in SCOPE), +0.2 sigma |
| quark 23, abs Vcb | Promotion: one-cell envelope over a leg with the covering saved (`PromotionPath`) | (pi + chi)/(Z - D pi) | conditional on Signed promotion return (SCOPE), +0.2 sigma |
| quark 13, abs Vub | Jump: two node legs and the boundary in series | 1/(2Z + pi) | Jump strip reduced to cited readings (SCOPE), -1.1 sigma |
| quark phase, delta | Interference at the removal corner (`EventTransfer.removal_corner`) | arccos(s13/(s12 abs Vcb)) | derived up to its sign, gamma +0.3 sigma |
| lepton 12, sin2 theta12 | omitted chart jump | pi/10 | named whole-jump share |
| lepton 13, sin2 theta13 | omitted chart promotion | 3/Z | named parallel one-leg weights |
| lepton 23, sin2 theta23 | omitted chart conduction | 1/2 + pi/42 | named basin strain |

Everything else the library exports is exact algebra on these seven (`CKM.ckm`, `Wolfenstein`,
`WolfensteinBar`, `TriangleAngles`, `TriangleGamma`; the PMNS phase uses the sum rule in
`ReferenceFlavor` and a supplied branch). An exported value has the worst status of the rows it reads.

## The channel: all nine transfers

- **Promotion read locally or at the output.** `CKM.ckm` sets b = p/H; a local reading gives
  V_cb = Hp (H = c13, a 10⁻⁵ effect). Named booking premise; settle only if a value needs it.

- **Promotion service identity.** Exhibit one feasible one-cell return whose payload work is exactly the two signed comparisons on both banks (SCOPE, Signed promotion return).
  Lead: the saving is the sphere's covering πD = 2πχ, two orientation streams at 2π each
  (`LightPair.pair_runs_closure`, `BoundaryInterface.streams_price`). The booking is the two signs of the
  temporal lepton axis on both walls. Time orientation ↔ stream is `LightPair.tracked_direction`, and the
  lepton axis is the clock row (`RequirementRows`). If the covering's D keys are the booked keys under that
  map, Rule 1 credit (the owner books the covering, `BoundaryCredits.shared_credit`) gives `signed_credit_iff`
  without a separate witness.

## Leptons

- **Chart and order.** Establish the one-leg identification for the three
  13 contributions at the packet interface. Determine whether the bare 13
  output is compulsory across the admitted passage orders.
- **12.** Establish the common half-turn aperture for the entire jump
  across the two carrier orbits.
- **23.** Identify the serviced channels and the source of the signed
  basin strain in the two local strengths.
- **Phase.** Establish selective column-two balance and the physical ordering and contrast of the quartet ports in both sectors (SCOPE).
- **Neutral labels.** Owned by ParticleConstants TODO, "Neutrino rows" (the PMNS readout needs
  its projectors and ordering).

## Named premises (not worked unless a value needs them)

- **Reference passage order.** Of the three forward-compatible orders, only conduction → jump →
  promotion passes the bare jump amplitude to V_ub unfiltered and gives `CKM.ckm` exactly
  (`QuarkPaths.jump_paths`). The order premise reduces to the route reading "V_ub is the isolated
  series jump" (SCOPE, "Quark transfer bookings"; OVERVIEW, "Order test").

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
