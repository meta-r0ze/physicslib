# ParticleTransfer — open work

What a transfer is, the nine transfers and the routes: [OVERVIEW](OVERVIEW.md). Work is organised
by transfer and route. The Flavor readout (CKM, PMNS) and its conventions come last.

## Status of the route amplitudes

| Entry | Route (quarks: active chart) | Form | Status |
|---|---|---|---|
| quark 12, abs Vus | Conduction: in-cycle share over 14 channels | pi/14 | cited readings (Closure; interface-limited conduction at the node's one boundary; Coherent return interface in SCOPE), +0.2 sigma |
| quark 23, abs Vcb | Promotion: one-cell envelope over a leg with the covering saved (`PromotionPath`) | (pi + chi)/(Z - D pi) | cited readings (Signed promotion return reduced in SCOPE), +0.2 sigma |
| quark 13, abs Vub | Jump: two node legs and the boundary in series | 1/(2Z + pi) | Jump strip reduced to cited readings (SCOPE), -1.1 sigma |
| quark phase, delta | Interference at the removal corner (`EventTransfer.removal_corner`) | arccos(s13/(s12 abs Vcb)) | derived up to its sign, gamma +0.3 sigma |
| lepton 12, sin2 theta12 | omitted chart jump | pi/10 | conditional on whole-jump conductance |
| lepton 13, sin2 theta13 | omitted chart promotion | 3/Z | cited readings (order is a named booking) |
| lepton 23, sin2 theta23 | omitted chart conduction | 1/2 + pi/42 | conditional on oriented half-turn excess |

Everything else the library exports is exact algebra on these seven (`CKM.ckm`, `Wolfenstein`,
`WolfensteinBar`, `TriangleAngles`, `TriangleGamma`; the PMNS phase uses the sum rule in
`ReferenceFlavor` and a supplied branch). An exported value has the worst status of the rows it reads.

## The channel: all nine transfers

- **Promotion read locally or at the output.** `CKM.ckm` sets b = p/H; a local reading gives
  V_cb = Hp (H = c13, a 10⁻⁵ effect). Named booking premise; settle only if a value needs it.

## Leptons

- **Chart and order.** Outlets and the one-leg chart are reduced to cited readings (SCOPE, Lepton 13).
  The ordered completion (jump → promotion → conduction leaves 13 bare) is a named booking, like the
  quark passage order.
- **12.** Derive the whole jump’s total current law across the ten channels (SCOPE, Lepton 12). A single passive strip also satisfies the port law.
  Upstream check: the quark in-cycle total π is PM-4 interface conduction (`HalfTurnAperture.in_cycle_share`),
  but that reading needs a continuous mode, and the jump is not continuous (`NodeBoundary.mode_continuous_iff`,
  PM-5 jump: non-adjacent, discontinuous). So `in_cycle_share` does not transfer to 12. A second candidate
  must also be excluded or adopted: if both lepton ends sit at the node (`NodeElimination` docstring), the
  strip loses its two Z legs and reads the bare boundary 1/π, not π/10. Decide between the aperture and the
  legless strip from PM, not from data (the two differ by about 1%).
- **23.** Derive the oriented excess of one half-turn on the μ row in units of mean strength per residual label (SCOPE, Lepton 23).
  Upstream lead: the sign is an orientation question, the same kind as Phase (thread G). The reference's
  wall is derived, not a convention (E8Action `ChiralityConvention.weak_acts_on_reference`), and
  `NodeBoundary.classWall` compares each class wall with it. Test whether the μ row is the row on the
  reference wall; if so, the excess sign is a cited reading and only its size π·T/42 needs work.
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
