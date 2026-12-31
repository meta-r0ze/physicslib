# ParticleTransfer — open work

What a transfer is, the nine transfers and the routes: [OVERVIEW](OVERVIEW.md). Work is organised
by transfer and route. The Flavor readout (CKM, PMNS) and its conventions come last.

## Status of the route amplitudes

| Entry | Route (quarks: active chart) | Form | Status |
|---|---|---|---|
| quark 12, abs Vus | Conduction: in-cycle share over 14 channels | pi/14 | cited readings (Closure; interface-limited conduction at the node's one boundary; Coherent return interface in SCOPE), +0.2 sigma |
| quark 23, abs Vcb | Promotion: one-cell envelope over a leg with the covering saved (`PromotionPath`) | (pi + chi)/(Z - D pi) | cited readings (Signed promotion return reduced in SCOPE), +0.2 sigma |
| quark 13, abs Vub | Jump: two node legs and the boundary in series | 1/(2Z + pi) | Jump strip reduced to cited readings (SCOPE), -1.1 sigma |
| quark phase, delta | Interference at the removal corner (`EventTransfer.removal_corner`) | arccos(c12 c23 s13/(s12 s23)) | the only corner whose removal adds up (`QuarkPaths.adds_up_iff`), so alpha = 90 degrees; overall sign is the wall-naming convention (lepton sign follows), gamma +0.5 sigma |
| lepton 12, sin2 theta12 | omitted chart jump | pi/10 | conditional on whole-jump conductance |
| lepton 13, sin2 theta13 | omitted chart promotion | 3/Z | cited readings (order is a named booking) |
| lepton 23, sin2 theta23 | omitted chart conduction | 1/2 + pi/42 | cited readings (audit: share held on owner's wall) |

Everything else the library exports is exact algebra on these seven (`CKM.ckm`, `Wolfenstein`,
`WolfensteinBar`, `TriangleAngles`, `TriangleGamma`; the PMNS phase uses the sum rule in
`ReferenceFlavor` with ν₁ balance and the adjoint sign). An exported value has the worst status of the rows it reads.

## The channel: all nine transfers

- **Promotion read locally or at the output.** `CKM.ckm` sets b = p/H; a local reading gives
  V_cb = Hp (H = c13, a 10⁻⁵ effect). Named booking premise; settle only if a value needs it.

## Leptons

- **Chart and order.** Outlets and the one-leg chart are reduced to cited readings (SCOPE, Lepton 13).
  The ordered completion (jump → promotion → conduction leaves 13 bare) is a named booking, like the
  quark passage order.
- **12.** Moved to Named premises (whole-jump conductance).
- **23.** Reduced to cited readings (SCOPE, Lepton 23: `conducted_offset`, `atmospheric_wall`). Audit one step:
  the conducted share is held on the owner's wall.

## Named premises (not worked unless a value needs them)

- **Whole-jump conductance (lepton 12).** The complete omitted-chart jump carries total current
  π(r−l) over the ten channels (`LeptonRoutes.solar_current_iff`); Closure then gives π/10.
  Recorded under the lessons rule after two reductions. `in_cycle_share` does not apply: the jump
  is not continuous (`NodeBoundary.mode_continuous_iff`). The open alternative is the series strip.
  It keeps the two legs that the omitted chart forces (`LeptonRoutes.omitted_routes`: legs 2), so it
  reads like |V_ub|, 1/(2Z+π), not the bare boundary 1/π (an earlier note here assumed no legs; that
  contradicts the leg count). In `HalfTurnAperture.across_along_dual` terms the question is whether
  the jump crosses the half-turn (π, shared over ten channels) or runs along it (1/π per length).
  Lead: lepton states sit on the reference axis, and the sign is the only move that keeps an axis
  (E8Constants `CarrierActions.same_axis_iff`). Running along the boundary sweeps directions
  (Barbier), so a transfer that keeps the lepton axis can only cross. Open: why the quark jump may run
  along (its colour carriers enter the reference node, off their own axis) while the lepton jump may not.
  Reopen only with that argument as a theorem.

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

## Borrowed terms to replace

Names are fine. Here a borrowed term did work that PM or E8 has to do. The operation that takes its place is named, and what is left of the borrowed one is in the last column.

| Borrowed | In its place | Left |
| --- | --- | --- |
| Conductance of a lead with ten channels | `E8Transitions.OneWay.through`, `one_for_a_tick`: one way hands on one record for a tick at most. The share of a way was already from two streams (`ParticleSubstrate.HandoffAdmittance.through_eq_conductance`) | The number `π` for the whole jump. `OneWay.half_turn` has a window of `π` as half a record. So say why the angle reads the phase of the window and not the count |
