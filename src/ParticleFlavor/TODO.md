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

- **The node paths (|Vcb| and the 13 leg).** The remaining timed execution is tracked once in ParticleAction TODO,
  Node machine. `ParticleAction.NodeBoundary` supplies the class walls and
  leg counts, not a timed primitive path. ParticleAction `MaximinRefresh` proves the balanced service layer, but both tied stream
  families and all conditional reference quotas remain. No class-one/class-two change is mapped
  to a primitive service. The two-leg incidence theorem remains `LinkKronComparison.two_leg_from_incidence`.
  The node's interior is derived from the reference's coupling (`NodeBoundary.couples_iff`), under
  the cited reading that a system's interior is what its record couples to.
  Flavor's remaining aperture question is why the promotion uses one cell's envelope
  (`PromotionPath.vcb_eq`); the conductance formulas are unchanged.
- **Place of class 1 in the event order.** The completion is the ordered product
  (`CKM.ckm_eq_product`); forward composition fixes class 0 before class 2, and class 1's place
  moves J by at most 2.5% (`tools/ckm_order_check.py`). Needs ParticleAction K3 event transport (node slot
  order). Forward composition leaves three orders, not two. Construct the handoff's physical
  word, owner, slots and deadlines before assigning a cost or breaking the two stream-family
  tie. Equal per-handoff cost leaves all three tied. More precisely, derive the chronological
  reference-class sequence along
  NodeLaws.serviceTime/service_successor: the current product acts with references 2,1,0,
  corresponding to transfer classes 0,1,2. The factor block-form identities do not select
  that service map or chronological order. Derive the handoff/local-frame identification
  between factors fixing different references. Keep reference selection's physical price and
  disturbance admissions separate from the proved conditional node law.
- **The lepton 23 balance.** The lepton 23 entry is a balance, not a path: maximal `1/2 = 1/χ`
  (`PMNSGeometry.bareBisection`, the μ-τ balance of the sum rule `ReferenceFlavor.paper_on_rule`)
  plus a share `π/42`. Derive the balance, then the share (`42` reads as `2(ν + σ)` or `T − 1`;
  a common wall multiplier cancels, `ParticleAction.Flavor.Theta23Wall.common_wall_cancels`). Lead (2026-12-10): the
  observable is the μ–τ asymmetry `2 sin²θ₂₃ − 1 = π/21` (`ParticleAction.Flavor.Theta23Wall.asym_is_theta23`), a
  half-turn over `21` channels, the in-cycle share's form (`HalfTurnAperture`: the aperture is
  always the half-turn; a full turn over `T − 1` has no role in the library). So `21 = ν + σ` (the
  sector's carriers plus the `σ` directions a line part holds, `StrangeCarrier.lineFootprint`; the
  same `ν + σ` as PMAtoms `AlphaFinite.alphaCostScale`). Derive which channels a 23 transfer may use. The quark 23 has no balance (the second and third ParticleConstants rows are hierarchical).
  The balance's premise is reference-cost invariance: `ReferenceFlavor.reference_omitted_pair_balance`
  needs a cost invariant under the reference-omitted exchange `1 ↔ 2` (not a raw clock symmetry,
  `ParticleAction.Flavor.ExchangeConventions.reference_not_raw_clock_orbit`). Lead (2026-12-11): that exchange swaps the
  two node-crossing classes and flips the wall (`TransferGraph.reference_omitted_exchange_flips_wall`),
  so it swaps a 2-leg class with a 1-leg class (ParticleAction `NodeBoundary.legs`). A probe that sees the wall
  (the charged current, `TransferGraph.three_types`) is not invariant: this is the quark hierarchy.
  A wall-blind probe sees the two crossings as one type (`TransferGraph.two_types_blind`), so its
  cost is invariant and the balance follows. Test: is the PMNS readout wall-blind?
  Cheap test (2026-12-11), two facts that bear on it. (1) `ParticleAction.Flavor.Theta23Wall`: a common wall factor
  cancels (`common_wall_cancels`), so a wall-blind readout gives the bare `1/2`; the `π/21` share then
  needs wall overlaps that differ between the μ and τ readouts (`wall_only`). (2) The neutrino is the
  one protocol with a copy on one wall only (ParticleAction `ProtocolInventory.wall_inventory`: the static wall
  has a vacancy there; `ControlledGluedRegister`: the static neutral slot is the neutrino's crossing
  partner). Quark protocols have copies on both walls, so the other-wall class is a 2-leg excursion
  to a real state; for the lepton the same class lands on the vacancy. This may be why the lepton 13
  is `3/Z` (outlets in parallel) and not the quark 13's `1/(2Z + π)` (two legs in series). Not yet
  shown: that the lepton transfer through the other-wall class has no legs, and the PMNS row/column
  map (Frames) that says which label states are μ and τ. Frames first: they decide the labels.
- **Frames** (no longer blocked: the address tie is the wall-name convention, the glue steps are
  `ParticleAction.Flavor.GenerationCurrent`, the family order is ParticleConstants `MassHop.ladder_order`). Whether the observed matrix is `J` or `U_uᴴ J U_d`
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
  Open: is the quark readout's one-label shift derived (a property of the up–down pair, `U_uᴴ J U_d`),
  or a fitted naming? Review this first: by the ParticleConstants order the CKM names are the odd ones out.
- **The CKM phase: a lepton cross-check.** Its size is derived: the conjugate event's reverse jump
  removes a subset of the forward two-step's transitions (`EventTransfer.removal_corner`), so
  `CKM.δ = arccos(s₁₃/(s₁₂|V_cb|)) = 67.10°` (γ `67.06°`). The weights are the sector readout used
  for every modulus (`EventTransfer` docstring). Ruled-out routes are in the same docstring. The sign
  is a naming convention, not an open input (zoom-out 2026-12-10): swapping the wall names conjugates
  the flux, `J → −J` (`LinkFlux.flux_swapped`), and swaps the forward event with its conjugate (the
  conjugate runs the other wall's way, `ParticleAction.Flavor.GenerationCurrent`), i.e. matter with antimatter. So `sign J`
  only says which events are called matter; the positive branch names the reference wall's forward
  events matter, the same naming PMCosmology's baryon sign uses (`Downstream.pmJ_pos`). Open: apply
  the same removal booking to the lepton sector once the PMNS row/column map is fixed (Frames, above),
  and compare with the sum-rule phase (`ReferenceFlavor`).
- The undressed muon calibration of the outlet scalar. The common scalar on the admitted quark
  channels follows from Closure (`DressingInheritance.closure_contact_deficit`); why the muon
  strength carries no outlet factor is the application reading (on-axis refresh,
  `refresh_along_own_axis`), not yet derived.

## Blocked on ParticleAction

Each item names the ParticleAction work it waits on (ParticleAction TODO).

- **Admission.** The event is an admitted transition with Born branch weights (`FlavorTransition`).
  Open: each label state's record as its ParticleAction catalogue mode; the companion update
  (`ParticleAction.Flavor.InCycleEvent.selected_encode`); RingReceiver field identification (ParticleAction K2).

## Downstream needs

- Bound the glue (generation-changing) amplitudes once the event exists (ParticleAction
  `FootprintNoGo.generation_preserved_iff`); Decay needs the bound before inferring long lifetimes.
- Derive μ → eγ suppression from the current, mixing and loop kernel (ParticleConstants `RowRecord.muonComposite`,
  `CompositeTransition`); `CatalogueSelection.radiative_template` gives no amplitude.
- Keep both first-row readings visible downstream: `HadronTransitions.TauHadronic` reports
  `RtauUndressed`/`BeUndressed` (raw `vud`, `vus`) and `RtauDressed`/`BeDressed` (uniform `q`,
  `q² = 515/516`), neither canonical. Data pulls are in e8p (`tau_be_*`, `r_tau_*`, `tau_lifetime_s_*`).


## Ownership split (audit only)

- Resolve the nine complete-partition boundary edges listed in tools/flavor_split_report.md:
  separate rate/flux wrappers from AllRootRestoration and TransferWorkLaw's Action core, and
  split the root facade's Action and Transitions exports. Preserve one work/queue definition.
- Before executing proposed move waves, settle namespace/API rewrites and mixed-file cuts.
  The 14 isolated-safe modules and 70-module dependency-closed plan are import audits, not
  authorization to move files in this task. Keep the remaining 14 modules blocked until their
  later-library dependencies are removed or the primary ownership proposal is revised.
