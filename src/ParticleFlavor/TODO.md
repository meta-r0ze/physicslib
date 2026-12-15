# ParticleFlavor — open work

What Flavor is: OVERVIEW. Status of the six inputs:

| Entry | Form | Path | Status |
|---|---|---|---|
| quark 12, abs Vus | pi/14 | in-cycle share (14 channels) | cited readings (Closure, PM-4), +0.2 sigma |
| lepton 12, sin2 theta12 | pi/10 | in-cycle share (10 channels) | same, +0.8 sigma |
| quark 13, abs Vub | 1/(2Z + pi) | two node legs and the boundary in series | path form; rests on ParticleAction adjacency, -1.1 sigma |
| lepton 13, sin2 theta13 | 3/Z | three spatial outlets in parallel | event law (shared with the dressing), -0.1 sigma |
| quark 23, abs Vcb | (pi + chi)/(Z - D pi) | one-cell envelope over a leg with the covering saved (`PromotionPath`) | lead; rests on ParticleAction adjacency and the one-cell aperture, +0.2 sigma |
| lepton 23, sin2 theta23 | 1/2 + pi/42 | balance plus a share | supplied, +1.2 sigma (IC19; the IC24 octant is the other side) |
| quark phase, delta | arccos(s13/(s12 abs Vcb)) | removal corner (`EventTransfer.removal_corner`) | derived up to its sign, gamma +0.3 sigma |

Everything else Flavor exports is a function of these seven: the CKM matrix (`CKM.ckm`), the
Wolfenstein and barred pairs, the triangle angles and `J` are exact algebra on them (`Wolfenstein`,
`WolfensteinBar`, `TriangleAngles`, `TriangleGamma`); the PMNS phase is the sum rule on the three
lepton entries (`ReferenceFlavor`). So the status of any exported value is the worst status of the
rows it reads. The supplied row is lepton 23, read only by PMNS outputs.

**Status (2026-12-10).** Six of seven rows are paths or derived; the phase's size is derived. What
is left in Flavor itself: the lepton 23 row (supplied; the one row with no path), the frames
(which also give the lepton cross-check of the phase), the undressed muon calibration, and the
aperture question for |Vcb|. The phase's sign is a naming convention (below). The node paths,
admission and workload wait on ParticleAction. Most of what is hard here is ParticleAction's open work. Do those in ParticleAction first.

## Flavor-native (doable now)

- **First transfer amplitude.** Establish whether the quark half-turn
  constrains the sum of serviced amplitude magnitudes, the probabilities
  or the generator angles. Identify the local channel read by s12 and
  test whether the 6 and 8 carrier orbits pay the same marginal change
  price under the same load. Apply `FirstSelection.selected_return`
  only after the service and clean budget are justified.

- **Crossing coefficients.** Derive unit aperture width and ownership of
  the covering saving for promotion. Derive the unit-width boundary and
  series transport for the 13 jump. QuarkAction gives the necessary tests.
- **Place of class 1 in the event order.** The completion is the ordered product
  (`CKM.ckm_eq_product`); forward composition fixes class 0 before class 2, and class 1's place
  moves J by at most 2.5% (`tools/ckm_order_check.py`). Needs ParticleAction K3 event transport (node slot
  order). Forward composition leaves three orders, not two. Construct the handoff's physical
  word, owner, slots and deadlines before assigning a cost or breaking the two stream-family
  tie. Equal per-handoff cost leaves all three tied. More precisely, derive the chronological
  reference-class sequence along
  NodeLaws.serviceTime/service_successor: the current product acts with references 2,1,0,
  corresponding to transfer classes 0,1,2. The factor block-form identities do not select
  that service map or chronological order. Derive the physical implementation of the frame change
  between factors fixing different references (ScheduledCKM and NodeFrame). Keep reference selection's physical price and
  disturbance admissions separate from the proved conditional node law.
- **The lepton 23 balance.** The lepton 23 entry is a balance, not a path: maximal `1/2 = 1/χ`
  (`PMNSGeometry.bareBisection`, the μ-τ balance of the sum rule `ReferenceFlavor.paper_on_rule`)
  plus a share `π/42`. Derive the balance, then the share (`42` reads as `2(ν + σ)` or `T − 1`;
  a common wall multiplier cancels, `ParticleAction.Flavor.Theta23Wall.common_wall_cancels`). Lead (2026-12-10): the
  observable is the μ–τ asymmetry `2 sin²θ₂₃ − 1 = π/21` (`ParticleAction.Flavor.Theta23Wall.asym_is_theta23`), a
  half-turn over `21` channels, the in-cycle share's form (`HalfTurnAperture`: the aperture is
  always the half-turn; a full turn over `T − 1` has no role in the library). So `21 = ν + σ` (the
  sector's carriers plus the `σ` directions a line part holds, `StrangeCarrier.lineFootprint`; the
  same `ν + σ` as PMAtoms `AlphaFinite.alphaCostScale`). Derive which channels a 23 transfer may use and the overlap condition in LeptonAction.share_iff. The quark 23 has no balance (the second and third ParticleConstants rows are hierarchical).
  The balance's premise is reference-cost invariance: `ReferenceFlavor.reference_omitted_pair_balance`
  needs a cost invariant under the reference-omitted exchange `1 ↔ 2` (not a raw clock symmetry,
  `ParticleAction.Flavor.ExchangeConventions.reference_not_raw_clock_orbit`). Lead (2026-12-11): that exchange swaps the
  two node-crossing classes and flips the wall (`TransferGraph.reference_omitted_exchange_flips_wall`),
  so it swaps a 2-leg class with a 1-leg class (ParticleAction `NodeBoundary.legs`). A probe that sees the wall
  (the charged current, `TransferGraph.three_types`) is not invariant: this is the quark hierarchy.
  A wall-blind probe sees the two crossings as one type (`TransferGraph.two_types_blind`), so its
  cost is invariant and the balance follows. Test: is the PMNS readout wall-blind?
  Derive the external wall overlaps or unequal transport before projection.
  Determine whether the other-wall excursion has an occupied intermediate
  state in the lepton transport and whether an outlet sum replaces the
  series legs. Identify which output projectors are μ and τ and which
  neutral column is prepared.
- **Frames.** Derive the sector eigenprojectors in the interaction basis.
  Use the wall naming, ParticleAction.Flavor.GenerationCurrent glue steps
  and ParticleConstants MassHop.ladder_order. Determine whether the
  observed matrix is `J` or `U_uᴴ J U_d`
  (`ReferenceSelection.invariant_cost_tie`, `NativeMassBasis.diagonalizes_link`); the wire's three
  coordinates as generation keys (`OtherWallFlipEvent`, `CyclicSeesaw`); the PMNS row/column map
  (`ReferenceFlavor.reference_omitted_pair_balance`, ParticleConstants `MassHop.ladder_order`). Tests so far:
  the frames alone do not give the CKM (|Vub/Vcb| = sqrt(mu/mc) = 0.045 against 0.093); the same
  wire in both sectors gives |V| near the identity (`tools/wire_tier_check.py`); GST matches
  `CKM.s12` at a relative phase 85.1 degrees. Lead for the PMNS sign (2026-12-10): the lepton
  balance is the fixed point of the reference-omitted exchange (`ReferenceFlavor`), and that
  exchange reverses the incidence orientation (`LinkFlux.reference_omitted_exchange_reverses_orientation`).
  If the lepton readout frame is the exchanged one relative to the quark frame, `J_PMNS` has the
  opposite sign to `J_CKM` under one wall naming: the negative-sine branch, as the data prefer.
  Test once the row/column map is fixed.
  Frame check (2026-12-11). Label states are omitted classes (generation `g` omits class `g`;
  `indexTransport`: placed `p` is omitted `p − 1`). the derived mass order in ParticleConstants (`MassHop.ladder_order`,
  the same for charged leptons, down and up quarks, `declared_tier_sets`) puts the first, second and
  third generations on omitted labels `0, 2, 1`. The quark readout (`TransferGraph.mode_ends`, the
  e8p names: in-cycle = s12, reference wall = |Vcb|, other wall = |Vub|) needs labels `2, 1, 0`. The
  two differ by the cyclic shift `l ↦ l − 1` (orientation kept, so the sign of J is unchanged).
  With the ParticleConstants order unshifted, the class transfers read: in-cycle (class 0) = 2–3, other wall
  (class 1) = 1–2, reference wall (class 2) = 1–3. For leptons that gives μ–τ in the cycle
  (balanced, lepton 23 ≈ 1/2), e–μ through the other wall (where the neutrino has no copy: a share,
  π/10, not two legs), and e–τ through the reference wall (one leg per outlet, 3/Z), which fits all
  three lepton forms. For quarks it would put the in-cycle share on |Vcb|, which the data rule out.
  Derive whether the first quark transfer acts on reduced active classes
  or on joint omitted labels. Use `ParticleAction.Flavor.ActiveAddress`
  to check the companion return and colour independence before identifying
  the reduced amplitude with the in-cycle share. Explain any difference
  between quark and lepton reductions using their local protocols.
- **Lepton phase.** Derive a phase-sensitive event law with an oriented reference or a different physical
  modulus map. LeptonAction.removal_excluded rules out applying the same
  quark removal equation to the declared three lepton magnitudes, even
  after permuting them. A column relabelling that changes the magnitudes
  would require a new test.
- The undressed muon calibration of the outlet scalar. The common scalar on the admitted quark
  channels follows from Closure (`DressingInheritance.closure_contact_deficit`); why the muon
  strength carries no outlet factor is the application reading (on-axis refresh,
  `refresh_along_own_axis`), still to be identified with a purely transverse response or another
  physical outlet law. Derive the impedances or prove zero reflected reserve for the relevant port.

## Blocked on ParticleAction

Each item names the ParticleAction work it waits on (ParticleAction TODO).

- **Admission.** The event is an admitted transition with Born branch weights (`FlavorTransition`).
  Identify each label state's catalogue mode and the RingReceiver fields
  (ParticleAction OVERVIEW, K2). Determine which records the physical
  current retains after `ParticleAction.Flavor.FirstTransfer.endpoints`
  and whether it executes the local decoder before reading a branch.

## Downstream needs

- Derive the small glue flag or a bound on the complex diagonal deficit from the
  admitted local update. Bound the generation-changing amplitudes (ParticleAction
  `FootprintNoGo.generation_preserved_iff`); Decay needs the bound before inferring long lifetimes.
- Derive μ → eγ suppression from the current, mixing and loop kernel (ParticleConstants `RowRecord.muonComposite`,
  `CompositeTransition`); `CatalogueSelection.radiative_template` gives no amplitude.

## Ownership split (audit only)

- Resolve the nine complete-partition boundary edges listed in tools/flavor_split_report.md:
  separate rate/flux wrappers from AllRootRestoration and TransferWorkLaw's Action core, and
  split the root facade's Action and Transitions exports. Preserve one work/queue definition.
- Before executing proposed move waves, settle namespace/API rewrites and mixed-file cuts.
  The 14 isolated-safe modules and 70-module dependency-closed plan are import audits, not
  authorization to move files in this task. Keep the remaining 14 modules blocked until their
  later-library dependencies are removed or the primary ownership proposal is revised.
