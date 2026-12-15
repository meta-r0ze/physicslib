# Flavor split audit (no moves)

Current source is `ParticleFlavor` (the user’s former PMFlavor). Baseline `4d6a866c`. The inventory covers every Lean module including the root facade.

Proposed paths are `ParticleAction.Flavor.<module>` / `ParticleTransitions.Flavor.<module>`; nested paths avoid basename collisions such as the existing Values facades. These are proposed import paths, not file or namespace mutations.

Action means mixing matrices, currents/vertices, phase/coherent propagation, node conductance/passages, or work per operation. Transitions means admitted before/product events, population rates, widths, event flux, or rate-calibration readouts. Born/probability algebra alone does not make a module Transitions. Mixed files receive a primary owner and an explicit split warning.

Import-safe means rank-compatible under the current AuditDependencies rules, with every direct importer rewired to the proposed path. It is not a proof of namespace/API/build compatibility. The isolated test keeps all other modules in Flavor; outgoing/incoming lists show the complete proposed partition. Audit harness modules are not ranked as Foundation. Every project import and incoming edge is listed below; Mathlib/Lean imports are omitted because they are ownership-neutral.

Inventory: 84 modules; 78 Action, 6 Transitions.

## Safe isolated moves now

`ParticleFlavor.ExchangeChirality`, `ParticleFlavor.ExchangeConventions`, `ParticleFlavor.FlavorConstants`, `ParticleFlavor.GenerationCurrent`, `ParticleFlavor.GenerationLink`, `ParticleFlavor.HalfTurnMixing`, `ParticleFlavor.InCycleEvent`, `ParticleFlavor.LabelResponseSelection`, `ParticleFlavor.MassTermLaw`, `ParticleFlavor.RefreshLabel`, `ParticleFlavor.SpectralVariance`, `ParticleFlavor.Theta23Wall`, `ParticleFlavor.TickPlacement`, `ParticleFlavor.TransitionSelection`

## Dependency-closed move waves (still audit only)

1. `ParticleFlavor.ExchangeChirality`, `ParticleFlavor.ExchangeConventions`, `ParticleFlavor.FlavorConstants`, `ParticleFlavor.GenerationCurrent`, `ParticleFlavor.GenerationLink`, `ParticleFlavor.HalfTurnMixing`, `ParticleFlavor.InCycleEvent`, `ParticleFlavor.LabelResponseSelection`, `ParticleFlavor.MassTermLaw`, `ParticleFlavor.RefreshLabel`, `ParticleFlavor.SpectralVariance`, `ParticleFlavor.Theta23Wall`, `ParticleFlavor.TickPlacement`, `ParticleFlavor.TransitionSelection`
2. `ParticleFlavor.CKM`, `ParticleFlavor.GenerationPersistence`, `ParticleFlavor.GenerationWeak`, `ParticleFlavor.GoldenGeometry`, `ParticleFlavor.OrientationDoublet`, `ParticleFlavor.SelectionSymmetry`, `ParticleFlavor.TransferGraph`
3. `ParticleFlavor.CKMDressing`, `ParticleFlavor.CPPhases`, `ParticleFlavor.EventTransfer`, `ParticleFlavor.FlavorTransition`, `ParticleFlavor.JarlskogReview`, `ParticleFlavor.PromotionPath`, `ParticleFlavor.SixHundredCell`, `ParticleFlavor.TriangleAngles`, `ParticleFlavor.UnitarityTriangle`, `ParticleFlavor.VubSeriesPath`, `ParticleFlavor.Wolfenstein`
4. `ParticleFlavor.CKMClosure`, `ParticleFlavor.DressingChannels`, `ParticleFlavor.KronSeries`, `ParticleFlavor.Mixing`, `ParticleFlavor.PMNS`, `ParticleFlavor.TriangleGamma`, `ParticleFlavor.WolfensteinBar`
5. `ParticleFlavor.Downstream`, `ParticleFlavor.DressingEvent`, `ParticleFlavor.FlavorCurrent`, `ParticleFlavor.FlavorInvariants`, `ParticleFlavor.HalfTurnAperture`, `ParticleFlavor.InclusiveWidth`, `ParticleFlavor.PMNSIntervals`, `ParticleFlavor.TransferAmplitude`
6. `ParticleFlavor.CabibboDressing`, `ParticleFlavor.ConductionRule`, `ParticleFlavor.DressingInheritance`, `ParticleFlavor.GenerationBreaking`, `ParticleFlavor.MassMixing`, `ParticleFlavor.NativeFlavorCurrent`, `ParticleFlavor.PMNSGeometry`, `ParticleFlavor.WolfensteinOctant`
7. `ParticleFlavor.NativeFlavorPropagation`, `ParticleFlavor.NativeMassBasis`, `ParticleFlavor.ReferenceFlavor`, `ParticleFlavor.Values`, `ParticleFlavor.WeakCurrentBridge`
8. `ParticleFlavor.LightFlavorPreparation`, `ParticleFlavor.ReferenceSelection`, `ParticleFlavor.ReferenceSpectrum`
9. `ParticleFlavor.LabelOrderComparison`, `ParticleFlavor.LabelStationarity`, `ParticleFlavor.NativeReferenceFreedom`
10. `ParticleFlavor.ReferenceSafeRestoration`, `ParticleFlavor.RelativeFrameCost`
11. `ParticleFlavor.RootRepairSelection`
12. `ParticleFlavor.RestorationBudget`

70 modules are import-safe in these waves; 14 remain blocked. No wave was executed.

## Boundaries violated by the complete proposed partition

- `ParticleAction.Flavor → ParticleTransitions.Flavor.DressingInheritance`
- `ParticleAction.Flavor → ParticleTransitions.Flavor.FlavorTransition`
- `ParticleAction.Flavor → ParticleTransitions.Flavor.GenerationPersistence`
- `ParticleAction.Flavor → ParticleTransitions.Flavor.InclusiveWidth`
- `ParticleAction.Flavor → ParticleTransitions.Flavor.RestorationBudget`
- `ParticleAction.Flavor → ParticleTransitions.Flavor.TransitionSelection`
- `ParticleAction.Flavor.AllRootRestoration → ParticleTransitions.Flavor.TransitionSelection`
- `ParticleAction.Flavor.TransferWorkLaw → ParticleTransitions.Flavor.GenerationPersistence`
- `ParticleAction.Flavor.TransferWorkLaw → ParticleTransitions.Flavor.RestorationBudget`

These direct edges must be split, moved to a genuinely earlier owner, or replaced by a proved earlier API before the complete partition is import-safe. Merely adding back-edge permissions would preserve the architectural problem. Action modules downstream of one of these edges may also remain blocked even if their own immediate edge points to another Action module.

## Every module: primary ownership and exact proposed edges

### ParticleFlavor

**Action** — Mixed umbrella facade: Action ownership proposed, but rate exports must be split before moving.

Proposed: `ParticleAction.Flavor`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor → ParticleAction.Flavor.GenerationCurrent`; `ParticleAction.Flavor → ParticleAction.Flavor.GenerationWeak`; `ParticleAction.Flavor → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor → ParticleAction.Flavor.Mixing`; `ParticleAction.Flavor → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor → ParticleAction.Flavor.FlavorInvariants`; `ParticleAction.Flavor → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor → ParticleAction.Flavor.CKMClosure`; `ParticleAction.Flavor → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor → ParticleAction.Flavor.WolfensteinBar`; `ParticleAction.Flavor → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor → ParticleAction.Flavor.GoldenGeometry`; `ParticleAction.Flavor → ParticleAction.Flavor.SixHundredCell`; `ParticleAction.Flavor → ParticleAction.Flavor.PMNSGeometry`; `ParticleAction.Flavor → ParticleAction.Flavor.UnitarityTriangle`; `ParticleAction.Flavor → ParticleAction.Flavor.JarlskogReview`; `ParticleAction.Flavor → ParticleAction.Flavor.CPPhases`; `ParticleAction.Flavor → ParticleAction.Flavor.TriangleAngles`; `ParticleAction.Flavor → ParticleAction.Flavor.FlavorCurrent`; `ParticleAction.Flavor → ParticleAction.Flavor.MassMixing`; `ParticleAction.Flavor → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor → ParticleAction.Flavor.TriangleGamma`; `ParticleAction.Flavor → ParticleAction.Flavor.PMNSIntervals`; `ParticleAction.Flavor → ParticleAction.Flavor.MassTermLaw`; `ParticleAction.Flavor → ParticleAction.Flavor.GenerationLink`; `ParticleAction.Flavor → ParticleAction.Flavor.GenerationBreaking`; `ParticleAction.Flavor → ParticleTransitions.Flavor.GenerationPersistence`; `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceFlavor`; `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceSpectrum`; `ParticleAction.Flavor → ParticleAction.Flavor.SpectralVariance`; `ParticleAction.Flavor → ParticleAction.Flavor.LabelStationarity`; `ParticleAction.Flavor → ParticleAction.Flavor.NativeFlavorCurrent`; `ParticleAction.Flavor → ParticleAction.Flavor.NativeMassBasis`; `ParticleAction.Flavor → ParticleAction.Flavor.NativeFlavorPropagation`; `ParticleAction.Flavor → ParticleAction.Flavor.LightFlavorPreparation`; `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceSelection`; `ParticleAction.Flavor → ParticleAction.Flavor.NativeReferenceFreedom`; `ParticleAction.Flavor → ParticleAction.Flavor.LabelResponseSelection`; `ParticleAction.Flavor → ParticleAction.Flavor.SelectionSymmetry`; `ParticleAction.Flavor → ParticleTransitions.Flavor.TransitionSelection`; `ParticleAction.Flavor → ParticleAction.Flavor.LabelOrderComparison`; `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceSafeRestoration`; `ParticleAction.Flavor → ParticleAction.Flavor.RootRepairSelection`; `ParticleAction.Flavor → ParticleTransitions.Flavor.RestorationBudget`; `ParticleAction.Flavor → ParticleAction.Flavor.AllRootRestoration`; `ParticleAction.Flavor → ParticleAction.Flavor.LeptonAxisRestriction`; `ParticleAction.Flavor → ParticleAction.Flavor.RelativeFrameCost`; `ParticleAction.Flavor → ParticleAction.Flavor.TransferWorkLaw`; `ParticleAction.Flavor → ParticleAction.Flavor.SpectralGapOrder`; `ParticleAction.Flavor → ParticleAction.Flavor.SubstrateLink`; `ParticleAction.Flavor → ParticleAction.Flavor.ChordBranch`; `ParticleAction.Flavor → ParticleAction.Flavor.FlavorCoherence`; `ParticleAction.Flavor → ParticleAction.Flavor.WolfensteinOctant`; `ParticleAction.Flavor → ParticleAction.Flavor.CabibboDressing`; `ParticleAction.Flavor → E8Constants.ExchangeAxis`; `ParticleAction.Flavor → ParticleAction.Flavor.ExchangeChirality`; `ParticleAction.Flavor → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor → E8Transfer.ReferenceRouting`; `ParticleAction.Flavor → ParticleAction.Flavor.OrientationDoublet`; `ParticleAction.Flavor → ParticleAction.Flavor.EventTransfer`; `ParticleAction.Flavor → ParticleTransitions.Flavor.FlavorTransition`; `ParticleAction.Flavor → ParticleAction.Flavor.RefreshLabel`; `ParticleAction.Flavor → ParticleAction.Flavor.InCycleEvent`; `ParticleAction.Flavor → ParticleAction.Flavor.TransferAmplitude`; `ParticleAction.Flavor → ParticleAction.Flavor.ConductionRule`; `ParticleAction.Flavor → ParticleTransitions.Flavor.InclusiveWidth`; `ParticleAction.Flavor → E8Transfer.NodeElimination`; `ParticleAction.Flavor → ParticleAction.Flavor.DressingChannels`; `ParticleAction.Flavor → ParticleAction.Flavor.DressingEvent`; `ParticleAction.Flavor → ParticleTransitions.Flavor.DressingInheritance`; `ParticleAction.Flavor → ParticleAction.Flavor.HalfTurnMixing`; `ParticleAction.Flavor → ParticleAction.Flavor.VubSeriesPath`; `ParticleAction.Flavor → ParticleAction.Flavor.PromotionPath`; `ParticleAction.Flavor → ParticleAction.Flavor.KronSeries`; `ParticleAction.Flavor → ParticleAction.Flavor.HalfTurnAperture`; `ParticleAction.Flavor → ParticleAction.Flavor.Theta23Wall`; `ParticleAction.Flavor → ParticleAction.Flavor.TransferAmount`; `ParticleAction.Flavor → ParticleAction.Flavor.LinkKronComparison`; `ParticleAction.Flavor → ParticleAction.Flavor.LinkFlux`; `ParticleAction.Flavor → ParticleAction.Flavor.ThirdGenerationMixing`; `ParticleAction.Flavor → ParticleAction.Flavor.TickPlacement`; `ParticleAction.Flavor → ParticleAction.Flavor.WeakCurrentBridge`; `ParticleAction.Flavor → ParticleAction.Flavor.FalsifiablePredictions`; `ParticleAction.Flavor → ParticleAction.Flavor.Downstream`; `ParticleAction.Flavor → ParticleAction.Flavor.Values`; `ParticleAction.Flavor → ParticleAction.Flavor.NodeHopPhase`.

Incoming: `AuditDependencies → ParticleAction.Flavor`; `AuditStrict → ParticleAction.Flavor`.

### ParticleFlavor.AllRootRestoration

**Action** — Native root-word/operator repair and minimum price; terminal flux/density lemmas are mixed.

Proposed: `ParticleAction.Flavor.AllRootRestoration`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.AllRootRestoration → ParticleAction.Flavor.ReferenceSafeRestoration`; `ParticleAction.Flavor.AllRootRestoration → ParticleSubstrate.Interface`; `ParticleAction.Flavor.AllRootRestoration → ParticleTransitions.Flavor.TransitionSelection`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.AllRootRestoration`; `ParticleAction.Flavor.LeptonAxisRestriction → ParticleAction.Flavor.AllRootRestoration`.

### ParticleFlavor.CKM

**Action** — Mixing/node amplitude law: The CKM matrix: unitarity, determinant, Jarlskog invariant and the paper's values

Proposed: `ParticleAction.Flavor.CKM`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.CKM → ParticleAction.NodeLaws`; `ParticleAction.Flavor.CKM → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor.CKM → E8Substrate.Impedance`.

Incoming: `HadronConstants.ChannelShares → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.CKMDressing → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.CPPhases → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.FlavorInvariants → ParticleAction.Flavor.CKM`; `ParticleTransitions.Flavor.FlavorTransition → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.JarlskogReview → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.PromotionPath → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.TriangleAngles → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.UnitarityTriangle → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.VubSeriesPath → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.Wolfenstein → ParticleAction.Flavor.CKM`.

### ParticleFlavor.CKMClosure

**Action** — Mixing/node amplitude law: CKM closure conditional on complete three-generation mass bases

Proposed: `ParticleAction.Flavor.CKMClosure`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.CKMClosure → ParticleAction.Flavor.CKMDressing`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.CKMClosure`; `ParticleTransitions.Flavor.DressingInheritance → ParticleAction.Flavor.CKMClosure`; `ParticleAction.Flavor.FlavorCurrent → ParticleAction.Flavor.CKMClosure`.

### ParticleFlavor.CKMDressing

**Action** — Mixing/node amplitude law: What the 1/516 dressing predicts, and what it needs

Proposed: `ParticleAction.Flavor.CKMDressing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.CKMDressing → ParticleAction.Flavor.CKM`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor.CKMClosure → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor.CabibboDressing → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor.DressingChannels → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor.Mixing → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor.PMNS → ParticleAction.Flavor.CKMDressing`.

### ParticleFlavor.CPPhases

**Action** — Mixing/node amplitude law: The two CP phases, certified

Proposed: `ParticleAction.Flavor.CPPhases`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.CPPhases → ParticleAction.Flavor.CKM`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.CPPhases`; `ParticleAction.Flavor.TriangleGamma → ParticleAction.Flavor.CPPhases`.

### ParticleFlavor.CabibboDressing

**Action** — Mixing/node amplitude law: The Cabibbo dressing constant is a derived invariant expression

Proposed: `ParticleAction.Flavor.CabibboDressing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.CabibboDressing → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor.CabibboDressing → ParticleAction.Flavor.FlavorInvariants`; `ParticleAction.Flavor.CabibboDressing → E8Constants.FlavorDressing`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.CabibboDressing`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.CabibboDressing`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.CabibboDressing`.

### ParticleFlavor.ChordBranch

**Action** — Mixing/node amplitude law: The chord branch is a conditional time window

Proposed: `ParticleAction.Flavor.ChordBranch`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.ChordBranch → ParticleAction.Flavor.SpectralGapOrder`; `ParticleAction.Flavor.ChordBranch → E8Substrate.Impedance`; `ParticleAction.Flavor.ChordBranch → E8Substrate.E8Values`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ChordBranch`; `ParticleAction.Flavor.FlavorCoherence → ParticleAction.Flavor.ChordBranch`.

### ParticleFlavor.ConductionRule

**Action** — Mixing/node amplitude law: One rule for the in-cycle transfer in both sectors

Proposed: `ParticleAction.Flavor.ConductionRule`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.HalfTurnAperture`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.VubSeriesPath`.

Incoming: `HadronSubstrate.EventPassages → ParticleAction.Flavor.ConductionRule`; `ParticleAction.Flavor → ParticleAction.Flavor.ConductionRule`.

### ParticleFlavor.Downstream

**Action** — Mixing/node amplitude law: Downstream handoff: CP violation and its sign (Papers V and VI)

Proposed: `ParticleAction.Flavor.Downstream`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.UnitarityTriangle`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.Downstream`.

### ParticleFlavor.DressingChannels

**Action** — Mixing/node amplitude law: The channels that carry the `1/688`: exactly three, the spatial axes

Proposed: `ParticleAction.Flavor.DressingChannels`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.DressingChannels → ParticleAction.Flavor.CKMDressing`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.DressingChannels`; `ParticleAction.Flavor.DressingEvent → ParticleAction.Flavor.DressingChannels`.

### ParticleFlavor.DressingEvent

**Action** — Mixing/node amplitude law: The dressing loss is an event, so the time axis carries none of it: `1/516`

Proposed: `ParticleAction.Flavor.DressingEvent`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.DressingEvent → E8Constants.VevEvent`; `ParticleAction.Flavor.DressingEvent → ParticleAction.Flavor.DressingChannels`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.DressingEvent`; `ParticleTransitions.Flavor.DressingInheritance → ParticleAction.Flavor.DressingEvent`; `ParticleAction.Flavor.PMNSGeometry → ParticleAction.Flavor.DressingEvent`.

### ParticleFlavor.DressingInheritance

**Transitions** — Rate calibration/outlet readouts; amplitude-inheritance lemmas are mixed content.

Proposed: `ParticleTransitions.Flavor.DressingInheritance`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Flavor.DressingInheritance → ParticleTransitions.ChargedRowReadout`; `ParticleTransitions.Flavor.DressingInheritance → E8Constants.CarrierActions`; `ParticleTransitions.Flavor.DressingInheritance → ParticleAction.Flavor.CKMClosure`; `ParticleTransitions.Flavor.DressingInheritance → ParticleAction.Flavor.DressingEvent`.

Incoming: `ParticleAction.Flavor → ParticleTransitions.Flavor.DressingInheritance`.

### ParticleFlavor.EventTransfer

**Action** — Mixing/node amplitude law: The label changes of one charged-current event

Proposed: `ParticleAction.Flavor.EventTransfer`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.EventTransfer → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.EventTransfer → ParticleAction.Flavor.GenerationWeak`; `ParticleAction.Flavor.EventTransfer → E8Constants.CarrierActions`; `ParticleAction.Flavor.EventTransfer → PersistenceMechanics.RouteCount`; `ParticleAction.Flavor.EventTransfer → PersistenceMechanics.EventCount`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.EventTransfer`.

### ParticleFlavor.ExchangeChirality

**Action** — Mixing/node amplitude law: What separates the two node-crossing mixings: the wall a class sits on

Proposed: `ParticleAction.Flavor.ExchangeChirality`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.ExchangeChirality → ParticleSubstrate.Interface`; `ParticleAction.Flavor.ExchangeChirality → E8Constants.ExchangeAxis`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ExchangeChirality`; `ParticleAction.Flavor.TransferGraph → ParticleAction.Flavor.ExchangeChirality`.

### ParticleFlavor.ExchangeConventions

**Action** — Mixing/node amplitude law: Omitted-class exchanges and aligned E8 keys

Proposed: `ParticleAction.Flavor.ExchangeConventions`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.ExchangeConventions → ParticleAction.TrialityWalk`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.GenerationBreaking → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.LinkFlux → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.OrientationDoublet → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.ReferenceFlavor → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.TransferGraph → ParticleAction.Flavor.ExchangeConventions`.

### ParticleFlavor.FalsifiablePredictions

**Action** — Mixing/node amplitude law: The falsifiable prediction ledger

Proposed: `ParticleAction.Flavor.FalsifiablePredictions`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.WolfensteinOctant`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.CabibboDressing`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.SubstrateLink`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.TransferAmount`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.FalsifiablePredictions`.

### ParticleFlavor.FlavorCoherence

**Action** — Phase windows and restoration predicates, not event widths.

Proposed: `ParticleAction.Flavor.FlavorCoherence`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.FlavorCoherence → ParticleAction.Flavor.ChordBranch`; `ParticleAction.Flavor.FlavorCoherence → PersistenceMechanics.CoherentAction`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.FlavorCoherence`.

### ParticleFlavor.FlavorConstants

**Action** — Mixing/node amplitude law: Flavor constants and numerical enclosures

Proposed: `ParticleAction.Flavor.FlavorConstants`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor.CKM → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor.FlavorInvariants → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor.GoldenGeometry → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor.PMNS → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor.WolfensteinOctant → ParticleAction.Flavor.FlavorConstants`.

### ParticleFlavor.FlavorCurrent

**Action** — Interaction/current matrices and mass-basis mixing vertices, not a width.

Proposed: `ParticleAction.Flavor.FlavorCurrent`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.FlavorCurrent → E8Action.ChargedCurrent`; `ParticleAction.Flavor.FlavorCurrent → ParticleAction.Flavor.CKMClosure`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.FlavorCurrent`; `ParticleAction.Flavor.MassMixing → ParticleAction.Flavor.FlavorCurrent`; `ParticleAction.Flavor.NativeFlavorCurrent → ParticleAction.Flavor.FlavorCurrent`.

### ParticleFlavor.FlavorInvariants

**Action** — Mixing/node amplitude law: The canonical comparison formulas evaluated on substrate invariants

Proposed: `ParticleAction.Flavor.FlavorInvariants`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.FlavorInvariants → E8Substrate.E8Values`; `ParticleAction.Flavor.FlavorInvariants → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.FlavorInvariants → ParticleAction.Flavor.FlavorConstants`; `ParticleAction.Flavor.FlavorInvariants → ParticleAction.Flavor.PMNS`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.FlavorInvariants`; `ParticleAction.Flavor.CabibboDressing → ParticleAction.Flavor.FlavorInvariants`; `ParticleAction.Flavor.PMNSGeometry → ParticleAction.Flavor.FlavorInvariants`; `ParticleAction.Flavor.WolfensteinOctant → ParticleAction.Flavor.FlavorInvariants`.

### ParticleFlavor.FlavorTransition

**Transitions** — Admitted before/product transition and event Born readout.

Proposed: `ParticleTransitions.Flavor.FlavorTransition`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Flavor.FlavorTransition → ParticleAction.NodeRecord`; `ParticleTransitions.Flavor.FlavorTransition → ParticleAction.Flavor.CKM`; `ParticleTransitions.Flavor.FlavorTransition → ParticleTransitions.MuonTransition`.

Incoming: `ParticleAction.Flavor → ParticleTransitions.Flavor.FlavorTransition`.

### ParticleFlavor.GenerationBreaking

**Action** — Mixing/node amplitude law: The reference-only class stabilizer and its conditional link form

Proposed: `ParticleAction.Flavor.GenerationBreaking`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.GenerationBreaking → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.GenerationBreaking → ParticleAction.Flavor.GenerationLink`; `ParticleAction.Flavor.GenerationBreaking → ParticleAction.Flavor.PMNSIntervals`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.GenerationBreaking`; `ParticleAction.Flavor.ReferenceFlavor → ParticleAction.Flavor.GenerationBreaking`.

### ParticleFlavor.GenerationCurrent

**Action** — Mixing/node amplitude law: Generation changes within one convention: a carrier and a glue move, a directed cycle per wall

Proposed: `ParticleAction.Flavor.GenerationCurrent`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.GenerationCurrent → E8Action.GenerationOrientation`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.GenerationCurrent`; `ParticleAction.Flavor.GenerationWeak → ParticleAction.Flavor.GenerationCurrent`.

### ParticleFlavor.GenerationLink

**Action** — Mixing/node amplitude law: The generation update, its symmetric link, and what that selects

Proposed: `ParticleAction.Flavor.GenerationLink`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.GenerationLink → E8Action.GenerationEncoding`; `ParticleAction.Flavor.GenerationLink → E8Action.Generations`; `ParticleAction.Flavor.GenerationLink → E8Substrate.ChannelSymmetry`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.GenerationLink`; `ParticleAction.Flavor.GenerationBreaking → ParticleAction.Flavor.GenerationLink`; `ParticleTransitions.Flavor.GenerationPersistence → ParticleAction.Flavor.GenerationLink`; `ParticleAction.Flavor.SelectionSymmetry → ParticleAction.Flavor.GenerationLink`; `ParticleAction.Flavor.SpectralGapOrder → ParticleAction.Flavor.GenerationLink`; `ParticleAction.Flavor.SubstrateLink → ParticleAction.Flavor.GenerationLink`.

### ParticleFlavor.GenerationPersistence

**Transitions** — Population transfer rates, bounded inflow/outflow and balance.

Proposed: `ParticleTransitions.Flavor.GenerationPersistence`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Flavor.GenerationPersistence → PersistenceMechanics.CapacityPartitioning`; `ParticleTransitions.Flavor.GenerationPersistence → ParticleAction.Flavor.GenerationLink`.

Incoming: `ParticleAction.Flavor → ParticleTransitions.Flavor.GenerationPersistence`; `ParticleAction.Flavor.TransferWorkLaw → ParticleTransitions.Flavor.GenerationPersistence`.

### ParticleFlavor.GenerationWeak

**Action** — Mixing/node amplitude law: Which generation change the charged current's own carrier can make

Proposed: `ParticleAction.Flavor.GenerationWeak`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.GenerationWeak → ParticleAction.Flavor.GenerationCurrent`; `ParticleAction.Flavor.GenerationWeak → E8Constants.CarrierRepresentation`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.GenerationWeak`; `ParticleAction.Flavor.EventTransfer → ParticleAction.Flavor.GenerationWeak`.

### ParticleFlavor.GoldenGeometry

**Action** — Geometric comparison angles, not an event rate.

Proposed: `ParticleAction.Flavor.GoldenGeometry`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.GoldenGeometry → ParticleAction.Flavor.FlavorConstants`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.GoldenGeometry`; `ParticleAction.Flavor.SixHundredCell → ParticleAction.Flavor.GoldenGeometry`.

### ParticleFlavor.HalfTurnAperture

**Action** — Mixing/node amplitude law: `π` as a length and as an aperture: one Ohmic law for every mixing element

Proposed: `ParticleAction.Flavor.HalfTurnAperture`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.HalfTurnAperture → ParticleAction.Flavor.HalfTurnMixing`; `ParticleAction.Flavor.HalfTurnAperture → ParticleAction.Flavor.KronSeries`; `ParticleAction.Flavor.HalfTurnAperture → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.HalfTurnAperture → E8Substrate.CapacityBarbier`; `ParticleAction.Flavor.HalfTurnAperture → ParticleSubstrate.Interface`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.HalfTurnAperture`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.HalfTurnAperture`.

### ParticleFlavor.HalfTurnMixing

**Action** — Mixing/node amplitude law: The in-cycle mixing as a half-turn shared over the type-preserving channels (candidate)

Proposed: `ParticleAction.Flavor.HalfTurnMixing`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.HalfTurnMixing → E8Constants.CarrierRepresentation`.

Incoming: `HadronConstants.ChannelShares → ParticleAction.Flavor.HalfTurnMixing`; `ParticleAction.Flavor → ParticleAction.Flavor.HalfTurnMixing`; `ParticleAction.Flavor.HalfTurnAperture → ParticleAction.Flavor.HalfTurnMixing`.

### ParticleFlavor.InCycleEvent

**Action** — Mixing/node amplitude law: The E8 root word for the in-cycle generation edge

Proposed: `ParticleAction.Flavor.InCycleEvent`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.InCycleEvent → ParticleAction.ControlledGluedRegister`; `ParticleAction.Flavor.InCycleEvent → E8Action.GenerationHistory`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.InCycleEvent`; `ParticleAction.Flavor.OrientationDoublet → ParticleAction.Flavor.InCycleEvent`.

### ParticleFlavor.InclusiveWidth

**Transitions** — Inclusive charged-current width and label-sum readout.

Proposed: `ParticleTransitions.Flavor.InclusiveWidth`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Flavor.InclusiveWidth → ParticleTransitions.InclusiveMixing`; `ParticleTransitions.Flavor.InclusiveWidth → ParticleAction.Flavor.PMNS`.

Incoming: `ParticleAction.Flavor → ParticleTransitions.Flavor.InclusiveWidth`.

### ParticleFlavor.JarlskogReview

**Action** — Mixing/node amplitude law: The two Jarlskog values are different quantities

Proposed: `ParticleAction.Flavor.JarlskogReview`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.JarlskogReview → ParticleAction.Flavor.CKM`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.JarlskogReview`.

### ParticleFlavor.KronSeries

**Action** — Mixing/node amplitude law: Why a node-crossing amplitude is a series admittance: the link is a conserving network

Proposed: `ParticleAction.Flavor.KronSeries`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.KronSeries → ParticleAction.Flavor.VubSeriesPath`; `ParticleAction.Flavor.KronSeries → E8Action.KronReduction`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.KronSeries`; `ParticleAction.Flavor.HalfTurnAperture → ParticleAction.Flavor.KronSeries`; `ParticleAction.Flavor.LinkKronComparison → ParticleAction.Flavor.KronSeries`; `ParticleAction.Flavor.TransferAmplitude → ParticleAction.Flavor.KronSeries`.

### ParticleFlavor.LabelOrderComparison

**Action** — Mixing/node amplitude law: A joint-sector comparison can observe relative flavor mixing

Proposed: `ParticleAction.Flavor.LabelOrderComparison`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.LabelOrderComparison → E8Action.OrderComparison`; `ParticleAction.Flavor.LabelOrderComparison → ParticleAction.Flavor.ReferenceSelection`; `ParticleAction.Flavor.LabelOrderComparison → ParticleAction.Flavor.LabelResponseSelection`; `ParticleAction.Flavor.LabelOrderComparison → ParticleAction.Flavor.NativeFlavorPropagation`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.LabelOrderComparison`; `ParticleAction.Flavor.ReferenceSafeRestoration → ParticleAction.Flavor.LabelOrderComparison`; `ParticleAction.Flavor.RelativeFrameCost → ParticleAction.Flavor.LabelOrderComparison`.

### ParticleFlavor.LabelResponseSelection

**Action** — Unitary comparison overlaps and phase response, not an admitted decay rate.

Proposed: `ParticleAction.Flavor.LabelResponseSelection`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.LabelResponseSelection → E8Action.FlavorEvolution`; `ParticleAction.Flavor.LabelResponseSelection → E8Action.CommonResponse`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.LabelResponseSelection`; `ParticleAction.Flavor.LabelOrderComparison → ParticleAction.Flavor.LabelResponseSelection`.

### ParticleFlavor.LabelStationarity

**Action** — Mixing/node amplitude law: Quantitative stationarity test for the actual flavor Hamiltonian

Proposed: `ParticleAction.Flavor.LabelStationarity`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.LabelStationarity → ParticleAction.Flavor.ReferenceSpectrum`; `ParticleAction.Flavor.LabelStationarity → ParticleAction.Flavor.SpectralVariance`; `ParticleAction.Flavor.LabelStationarity → ParticleAction.Flavor.MassMixing`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.LabelStationarity`.

### ParticleFlavor.LeptonAxisRestriction

**Action** — Mixing/node amplitude law: The lepton-axis event restriction, derived from reference maintenance

Proposed: `ParticleAction.Flavor.LeptonAxisRestriction`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.LeptonAxisRestriction → ParticleAction.Flavor.MassTermLaw`; `ParticleAction.Flavor.LeptonAxisRestriction → ParticleAction.Flavor.AllRootRestoration`; `ParticleAction.Flavor.LeptonAxisRestriction → E8Constants.CarrierActions`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.LeptonAxisRestriction`.

### ParticleFlavor.LightFlavorPreparation

**Action** — Mixing/node amplitude law: An orthonormal family of the three actual light branches exists

Proposed: `ParticleAction.Flavor.LightFlavorPreparation`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.LightFlavorPreparation → E8Action.ControllerHamiltonian`; `ParticleAction.Flavor.LightFlavorPreparation → ParticleAction.Flavor.NativeFlavorPropagation`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.LightFlavorPreparation`.

### ParticleFlavor.LinkFlux

**Action** — Mixing/node amplitude law: Where a CP phase can sit on the incidence network: one flux per sector

Proposed: `ParticleAction.Flavor.LinkFlux`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.LinkFlux → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.LinkFlux → ParticleAction.Flavor.LinkKronComparison`; `ParticleAction.Flavor.LinkFlux → ParticleSubstrate.Interface`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.LinkFlux`; `ParticleAction.Flavor.NodeHopPhase → ParticleAction.Flavor.LinkFlux`; `ParticleAction.Flavor.ThirdGenerationMixing → ParticleAction.Flavor.LinkFlux`.

### ParticleFlavor.LinkKronComparison

**Action** — Mixing/node amplitude law: The admittance network is the Kron reduction of the generation–class incidence

Proposed: `ParticleAction.Flavor.LinkKronComparison`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.LinkKronComparison → ParticleAction.Flavor.SubstrateLink`; `ParticleAction.Flavor.LinkKronComparison → ParticleAction.Flavor.KronSeries`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.LinkKronComparison`; `ParticleAction.Flavor.LinkFlux → ParticleAction.Flavor.LinkKronComparison`.

### ParticleFlavor.MassMixing

**Action** — Mixing/node amplitude law: Freedom in supplied spectral frames

Proposed: `ParticleAction.Flavor.MassMixing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.MassMixing → E8Action.FlavorEvolution`; `ParticleAction.Flavor.MassMixing → ParticleAction.Flavor.FlavorCurrent`; `ParticleAction.Flavor.MassMixing → E8Constants.HermitianMass`; `ParticleAction.Flavor.MassMixing → E8Action.WallExchange`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.MassMixing`; `ParticleAction.Flavor.LabelStationarity → ParticleAction.Flavor.MassMixing`; `ParticleAction.Flavor.NativeFlavorPropagation → ParticleAction.Flavor.MassMixing`; `ParticleAction.Flavor.NativeMassBasis → ParticleAction.Flavor.MassMixing`.

### ParticleFlavor.MassTermLaw

**Action** — Mixing/node amplitude law: Which neutrino mass terms the hypercharge law and Economy allow

Proposed: `ParticleAction.Flavor.MassTermLaw`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.MassTermLaw → E8Constants.Hypercharge`; `ParticleAction.Flavor.MassTermLaw → E8Constants.CarrierRepresentation`; `ParticleAction.Flavor.MassTermLaw → ParticleSubstrate.Interface`; `ParticleAction.Flavor.MassTermLaw → E8Substrate.ChannelSymmetry`; `ParticleAction.Flavor.MassTermLaw → E8Constants.SectorObligations`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.MassTermLaw`; `ParticleAction.Flavor.LeptonAxisRestriction → ParticleAction.Flavor.MassTermLaw`.

### ParticleFlavor.Mixing

**Action** — Amplitude normalization and dressing probabilities; no physical time/rate selection.

Proposed: `ParticleAction.Flavor.Mixing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.Mixing → E8Action.CommonResponse`; `ParticleAction.Flavor.Mixing → ParticleAction.Flavor.CKMDressing`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.Mixing`.

### ParticleFlavor.NativeFlavorCurrent

**Action** — Spin/flavor current conjugation and amplitude matrices.

Proposed: `ParticleAction.Flavor.NativeFlavorCurrent`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.NativeFlavorCurrent → E8Action.FlavorWallReduction`; `ParticleAction.Flavor.NativeFlavorCurrent → ParticleAction.Flavor.FlavorCurrent`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.NativeFlavorCurrent`; `ParticleAction.Flavor.NativeMassBasis → ParticleAction.Flavor.NativeFlavorCurrent`; `ParticleAction.Flavor.WeakCurrentBridge → ParticleAction.Flavor.NativeFlavorCurrent`.

### ParticleFlavor.NativeFlavorPropagation

**Action** — Unitary light-branch propagation and supplied spectral mixing frames.

Proposed: `ParticleAction.Flavor.NativeFlavorPropagation`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.NativeFlavorPropagation → E8Action.FlavorWallReduction`; `ParticleAction.Flavor.NativeFlavorPropagation → E8Action.FlavorEvolution`; `ParticleAction.Flavor.NativeFlavorPropagation → ParticleAction.Flavor.MassMixing`; `ParticleAction.Flavor.NativeFlavorPropagation → E8Action.IsometricDynamics`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.NativeFlavorPropagation`; `ParticleAction.Flavor.LabelOrderComparison → ParticleAction.Flavor.NativeFlavorPropagation`; `ParticleAction.Flavor.LightFlavorPreparation → ParticleAction.Flavor.NativeFlavorPropagation`.

### ParticleFlavor.NativeMassBasis

**Action** — Native current expressed in the mass basis.

Proposed: `ParticleAction.Flavor.NativeMassBasis`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.NativeMassBasis → ParticleAction.Flavor.NativeFlavorCurrent`; `ParticleAction.Flavor.NativeMassBasis → ParticleAction.Flavor.MassMixing`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.NativeMassBasis`; `ParticleAction.Flavor.ReferenceSelection → ParticleAction.Flavor.NativeMassBasis`.

### ParticleFlavor.NativeReferenceFreedom

**Action** — Mixing/node amplitude law: The same native reference eigenstate survives distinct flavor links

Proposed: `ParticleAction.Flavor.NativeReferenceFreedom`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.NativeReferenceFreedom → ParticleAction.Flavor.ReferenceSelection`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.NativeReferenceFreedom`.

### ParticleFlavor.NodeHopPhase

**Action** — Mixing/node amplitude law: Testing a temporal phase for a node hop

Proposed: `ParticleAction.Flavor.NodeHopPhase`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.NodeHopPhase → PersistenceMechanics.InformationTransfer`; `ParticleAction.Flavor.NodeHopPhase → ParticleAction.Flavor.LinkFlux`; `ParticleAction.Flavor.NodeHopPhase → E8Transfer.WallHopPhase`; `ParticleAction.Flavor.NodeHopPhase → E8Action.ConfinedCarrier`; `ParticleAction.Flavor.NodeHopPhase → ParticleSubstrate.AlignedSpinLift`; `ParticleAction.Flavor.NodeHopPhase → ParticleAction.ChannelPlacement`; `ParticleAction.Flavor.NodeHopPhase → E8Constants.ExchangeAxis`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.NodeHopPhase`.

### ParticleFlavor.OrientationDoublet

**Action** — Mixing/node amplitude law: Coordinate orientation and the retained bank

Proposed: `ParticleAction.Flavor.OrientationDoublet`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.OrientationDoublet → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.OrientationDoublet → ParticleAction.Flavor.InCycleEvent`; `ParticleAction.Flavor.OrientationDoublet → ParticleAction.RefreshMap`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.OrientationDoublet`.

### ParticleFlavor.PMNS

**Action** — Lepton mixing matrix/angle comparison formulas.

Proposed: `ParticleAction.Flavor.PMNS`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.PMNS → ParticleAction.Flavor.CKMDressing`; `ParticleAction.Flavor.PMNS → ParticleAction.Flavor.FlavorConstants`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.FlavorInvariants → ParticleAction.Flavor.PMNS`; `ParticleTransitions.Flavor.InclusiveWidth → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.PMNSGeometry → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.PMNSIntervals → ParticleAction.Flavor.PMNS`.

### ParticleFlavor.PMNSGeometry

**Action** — Mixing/node amplitude law: The reactor angle as a node conductance into the spatial axes

Proposed: `ParticleAction.Flavor.PMNSGeometry`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.PMNSGeometry → ParticleAction.Flavor.PMNS`; `ParticleAction.Flavor.PMNSGeometry → ParticleAction.Flavor.FlavorInvariants`; `ParticleAction.Flavor.PMNSGeometry → E8Action.ChiralityConvention`; `ParticleAction.Flavor.PMNSGeometry → ParticleAction.Flavor.DressingEvent`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.PMNSGeometry`.

### ParticleFlavor.PMNSIntervals

**Action** — Certified intervals for supplied lepton mixing formulas.

Proposed: `ParticleAction.Flavor.PMNSIntervals`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.PMNSIntervals → ParticleAction.Flavor.PMNS`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.PMNSIntervals`; `ParticleAction.Flavor.GenerationBreaking → ParticleAction.Flavor.PMNSIntervals`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.PMNSIntervals`.

### ParticleFlavor.PromotionPath

**Action** — Mixing/node amplitude law: `|V_cb|` as the promotion path: a one-cell envelope through a leg whose covering is saved

Proposed: `ParticleAction.Flavor.PromotionPath`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.PromotionPath → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.PromotionPath → E8Substrate.E8Values`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.PromotionPath`.

### ParticleFlavor.ReferenceFlavor

**Action** — Mixing/node amplitude law: A conditional reference-pair balance

Proposed: `ParticleAction.Flavor.ReferenceFlavor`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.ReferenceFlavor → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.ReferenceFlavor → E8Constants.OnShell`; `ParticleAction.Flavor.ReferenceFlavor → ParticleAction.Flavor.GenerationBreaking`; `ParticleAction.Flavor.ReferenceFlavor → PersistenceMechanics.SelectionSymmetry`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceFlavor`; `ParticleAction.Flavor.ReferenceSelection → ParticleAction.Flavor.ReferenceFlavor`; `ParticleAction.Flavor.ReferenceSpectrum → ParticleAction.Flavor.ReferenceFlavor`.

### ParticleFlavor.ReferenceSafeRestoration

**Action** — Mixing/node amplitude law: An executable reference-preserving order repair and its minimum ledger

Proposed: `ParticleAction.Flavor.ReferenceSafeRestoration`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.ReferenceSafeRestoration → E8Action.OrderRestoration`; `ParticleAction.Flavor.ReferenceSafeRestoration → E8Action.Machine.RootOrderComparison`; `ParticleAction.Flavor.ReferenceSafeRestoration → ParticleAction.Flavor.LabelOrderComparison`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceSafeRestoration`; `ParticleAction.Flavor.AllRootRestoration → ParticleAction.Flavor.ReferenceSafeRestoration`; `ParticleAction.Flavor.RootRepairSelection → ParticleAction.Flavor.ReferenceSafeRestoration`.

### ParticleFlavor.ReferenceSelection

**Action** — Mixing/node amplitude law: What a persistent reference leaves available to a selection law

Proposed: `ParticleAction.Flavor.ReferenceSelection`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.ReferenceSelection → ParticleAction.Flavor.NativeMassBasis`; `ParticleAction.Flavor.ReferenceSelection → ParticleAction.Flavor.ReferenceFlavor`; `ParticleAction.Flavor.ReferenceSelection → E8Action.FlavorEvolution`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceSelection`; `ParticleAction.Flavor.LabelOrderComparison → ParticleAction.Flavor.ReferenceSelection`; `ParticleAction.Flavor.NativeReferenceFreedom → ParticleAction.Flavor.ReferenceSelection`; `ParticleAction.Flavor.RelativeFrameCost → ParticleAction.Flavor.ReferenceSelection`.

### ParticleFlavor.ReferenceSpectrum

**Action** — Mixing/node amplitude law: The PMNS rows are not stationary references

Proposed: `ParticleAction.Flavor.ReferenceSpectrum`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.ReferenceSpectrum → ParticleAction.Flavor.ReferenceFlavor`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ReferenceSpectrum`; `ParticleAction.Flavor.LabelStationarity → ParticleAction.Flavor.ReferenceSpectrum`.

### ParticleFlavor.RefreshLabel

**Action** — Mixing/node amplitude law: The weak refresh keeps the label

Proposed: `ParticleAction.Flavor.RefreshLabel`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.RefreshLabel → E8Constants.CarrierActions`; `ParticleAction.Flavor.RefreshLabel → E8Action.SignFlip`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.RefreshLabel`.

### ParticleFlavor.RelativeFrameCost

**Action** — Mixing/node amplitude law: A cost that prices relative sector frames by spectral gap

Proposed: `ParticleAction.Flavor.RelativeFrameCost`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.RelativeFrameCost → ParticleAction.Flavor.SelectionSymmetry`; `ParticleAction.Flavor.RelativeFrameCost → ParticleAction.Flavor.LabelOrderComparison`; `ParticleAction.Flavor.RelativeFrameCost → ParticleAction.Flavor.ReferenceSelection`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.RelativeFrameCost`; `ParticleAction.Flavor.TransferAmount → ParticleAction.Flavor.RelativeFrameCost`; `ParticleAction.Flavor.TransferWorkLaw → ParticleAction.Flavor.RelativeFrameCost`.

### ParticleFlavor.RestorationBudget

**Transitions** — Repair capacity, minimum event flux and density; mixed work-budget core.

Proposed: `ParticleTransitions.Flavor.RestorationBudget`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Flavor.RestorationBudget → ParticleAction.Flavor.RootRepairSelection`; `ParticleTransitions.Flavor.RestorationBudget → ParticleTransitions.Flavor.TransitionSelection`.

Incoming: `ParticleAction.Flavor → ParticleTransitions.Flavor.RestorationBudget`; `ParticleAction.Flavor.TransferWorkLaw → ParticleTransitions.Flavor.RestorationBudget`.

### ParticleFlavor.RootRepairSelection

**Action** — Minimum native repair word/action and conditional persistence selection.

Proposed: `ParticleAction.Flavor.RootRepairSelection`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.RootRepairSelection → ParticleAction.Flavor.ReferenceSafeRestoration`; `ParticleAction.Flavor.RootRepairSelection → ParticleSubstrate.Interface`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.RootRepairSelection`; `ParticleTransitions.Flavor.RestorationBudget → ParticleAction.Flavor.RootRepairSelection`.

### ParticleFlavor.SelectionSymmetry

**Action** — Mixing/node amplitude law: A unique optimum must inherit the symmetries of its admissible cost

Proposed: `ParticleAction.Flavor.SelectionSymmetry`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.SelectionSymmetry → ParticleAction.Flavor.GenerationLink`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.SelectionSymmetry`; `ParticleAction.Flavor.RelativeFrameCost → ParticleAction.Flavor.SelectionSymmetry`.

### ParticleFlavor.SixHundredCell

**Action** — Finite geometry supplying candidate mixing angles.

Proposed: `ParticleAction.Flavor.SixHundredCell`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.SixHundredCell → ParticleAction.Flavor.GoldenGeometry`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.SixHundredCell`.

### ParticleFlavor.SpectralGapOrder

**Action** — Mixing/node amplitude law: The three pair gaps are ordered by the spectrum, not free

Proposed: `ParticleAction.Flavor.SpectralGapOrder`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.SpectralGapOrder → ParticleAction.Flavor.TransferWorkLaw`; `ParticleAction.Flavor.SpectralGapOrder → E8Action.FlavorEvolution`; `ParticleAction.Flavor.SpectralGapOrder → ParticleAction.Flavor.GenerationLink`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.SpectralGapOrder`; `ParticleAction.Flavor.ChordBranch → ParticleAction.Flavor.SpectralGapOrder`; `ParticleAction.Flavor.SubstrateLink → ParticleAction.Flavor.SpectralGapOrder`.

### ParticleFlavor.SpectralVariance

**Action** — Mixing/node amplitude law: The minimum stationarity residual of three spectral components

Proposed: `ParticleAction.Flavor.SpectralVariance`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.SpectralVariance`; `ParticleAction.Flavor.LabelStationarity → ParticleAction.Flavor.SpectralVariance`.

### ParticleFlavor.SubstrateLink

**Action** — Mixing/node amplitude law: A link derived from the substrate, not postulated

Proposed: `ParticleAction.Flavor.SubstrateLink`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.SubstrateLink → ParticleAction.Flavor.GenerationLink`; `ParticleAction.Flavor.SubstrateLink → ParticleAction.Flavor.SpectralGapOrder`.

Incoming: `PMAtoms.LinkModes → ParticleAction.Flavor.SubstrateLink`; `ParticleAction.Flavor → ParticleAction.Flavor.SubstrateLink`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.SubstrateLink`; `ParticleAction.Flavor.LinkKronComparison → ParticleAction.Flavor.SubstrateLink`.

### ParticleFlavor.Theta23Wall

**Action** — Mixing/node amplitude law: What a `θ₂₃` construction must supply: a common wall factor cancels

Proposed: `ParticleAction.Flavor.Theta23Wall`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.Theta23Wall`.

### ParticleFlavor.ThirdGenerationMixing

**Action** — Mixing/node amplitude law: A conserving network does not mix its heaviest generation

Proposed: `ParticleAction.Flavor.ThirdGenerationMixing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.ThirdGenerationMixing → ParticleAction.Flavor.LinkFlux`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.ThirdGenerationMixing`.

### ParticleFlavor.TickPlacement

**Action** — Mixing/node amplitude law: Where in the tick an insertion sits does not change its light-mode element

Proposed: `ParticleAction.Flavor.TickPlacement`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Flavor.TickPlacement → E8Constants.ExchangeAxis`; `ParticleAction.Flavor.TickPlacement → E8Action.LabelInsertion`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.TickPlacement`.

### ParticleFlavor.TransferAmount

**Action** — Positive amplitude-transfer work and zero-work no-transfer criterion (mixed dependencies).

Proposed: `ParticleAction.Flavor.TransferAmount`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.TransferAmount → ParticleAction.Flavor.TransferWorkLaw`; `ParticleAction.Flavor.TransferAmount → ParticleAction.Flavor.RelativeFrameCost`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.TransferAmount`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.TransferAmount`.

### ParticleFlavor.TransferAmplitude

**Action** — Mixing/node amplitude law: Amplitude rules for the node-crossing transfers

Proposed: `ParticleAction.Flavor.TransferAmplitude`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.TransferAmplitude → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.TransferAmplitude → ParticleAction.Flavor.VubSeriesPath`; `ParticleAction.Flavor.TransferAmplitude → ParticleAction.Flavor.KronSeries`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.TransferAmplitude`.

### ParticleFlavor.TransferGraph

**Action** — Mixing/node amplitude law: The label state transfers on E8 and their types

Proposed: `ParticleAction.Flavor.TransferGraph`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.TransferGraph → ParticleAction.NodeBoundary`; `ParticleAction.Flavor.TransferGraph → ParticleAction.Flavor.ExchangeConventions`; `ParticleAction.Flavor.TransferGraph → ParticleAction.Flavor.ExchangeChirality`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.EventTransfer → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.HalfTurnAperture → ParticleAction.Flavor.TransferGraph`; `ParticleAction.Flavor.TransferAmplitude → ParticleAction.Flavor.TransferGraph`.

### ParticleFlavor.TransferWorkLaw

**Action** — Spectral work per transfer and pair choice; imports rate/budget bridges (mixed).

Proposed: `ParticleAction.Flavor.TransferWorkLaw`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.TransferWorkLaw → ParticleAction.Flavor.RelativeFrameCost`; `ParticleAction.Flavor.TransferWorkLaw → ParticleTransitions.Flavor.GenerationPersistence`; `ParticleAction.Flavor.TransferWorkLaw → ParticleTransitions.Flavor.RestorationBudget`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.TransferWorkLaw`; `ParticleAction.Flavor.SpectralGapOrder → ParticleAction.Flavor.TransferWorkLaw`; `ParticleAction.Flavor.TransferAmount → ParticleAction.Flavor.TransferWorkLaw`.

### ParticleFlavor.TransitionSelection

**Transitions** — Required-work constraints on flux and dissipation/rate minima.

Proposed: `ParticleTransitions.Flavor.TransitionSelection`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Flavor → ParticleTransitions.Flavor.TransitionSelection`; `ParticleAction.Flavor.AllRootRestoration → ParticleTransitions.Flavor.TransitionSelection`; `ParticleTransitions.Flavor.RestorationBudget → ParticleTransitions.Flavor.TransitionSelection`.

### ParticleFlavor.TriangleAngles

**Action** — Mixing/node amplitude law: `sin 2β`, `|V_td|` and `|V_ts|` of the geometric CKM matrix, certified

Proposed: `ParticleAction.Flavor.TriangleAngles`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.TriangleAngles → ParticleAction.Flavor.CKM`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.TriangleAngles`; `ParticleAction.Flavor.TriangleGamma → ParticleAction.Flavor.TriangleAngles`.

### ParticleFlavor.TriangleGamma

**Action** — Certified CKM triangle-angle comparison.

Proposed: `ParticleAction.Flavor.TriangleGamma`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.TriangleGamma → ParticleAction.Flavor.TriangleAngles`; `ParticleAction.Flavor.TriangleGamma → ParticleAction.Flavor.CPPhases`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.TriangleGamma`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.TriangleGamma`.

### ParticleFlavor.UnitarityTriangle

**Action** — Mixing/node amplitude law: Every unitarity triangle has area |J|/2

Proposed: `ParticleAction.Flavor.UnitarityTriangle`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.UnitarityTriangle → ParticleAction.Flavor.CKM`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.UnitarityTriangle`; `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.UnitarityTriangle`.

### ParticleFlavor.Values

**Action** — Mixing-value facade; keep rate exports separate if added.

Proposed: `ParticleAction.Flavor.Values`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.Values → E8Substrate.E8Values`; `ParticleAction.Flavor.Values → E8Action.TextureZero`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.CabibboDressing`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.PMNSIntervals`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.TriangleGamma`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.WolfensteinBar`.

Incoming: `HadronTransitions.ChargedCurrentRate → ParticleAction.Flavor.Values`; `HadronTransitions.KaonPionRatio → ParticleAction.Flavor.Values`; `HadronTransitions.KaonWidth → ParticleAction.Flavor.Values`; `HadronTransitions.NeutronContinuum → ParticleAction.Flavor.Values`; `HadronTransitions.TauHadronic → ParticleAction.Flavor.Values`; `PMCosmology.Primordial → ParticleAction.Flavor.Values`; `ParticleAction.Flavor → ParticleAction.Flavor.Values`.

### ParticleFlavor.VubSeriesPath

**Action** — Mixing/node amplitude law: `|V_ub|` as the admittance of a two-leg series path

Proposed: `ParticleAction.Flavor.VubSeriesPath`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.VubSeriesPath → ParticleAction.Flavor.CKM`; `ParticleAction.Flavor.VubSeriesPath → E8Transfer.NodeElimination`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.VubSeriesPath`; `ParticleAction.Flavor.ConductionRule → ParticleAction.Flavor.VubSeriesPath`; `ParticleAction.Flavor.KronSeries → ParticleAction.Flavor.VubSeriesPath`; `ParticleAction.Flavor.TransferAmplitude → ParticleAction.Flavor.VubSeriesPath`.

### ParticleFlavor.WeakCurrentBridge

**Action** — Mixing/node amplitude law: The native flavor current *is* the Paper-II V−A chiral current

Proposed: `ParticleAction.Flavor.WeakCurrentBridge`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.WeakCurrentBridge → ParticleAction.Flavor.NativeFlavorCurrent`; `ParticleAction.Flavor.WeakCurrentBridge → E8Action.WeakVertex`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.WeakCurrentBridge`.

### ParticleFlavor.Wolfenstein

**Action** — Mixing/node amplitude law: Wolfenstein parameters of the geometric CKM matrix

Proposed: `ParticleAction.Flavor.Wolfenstein`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.Wolfenstein → ParticleAction.Flavor.CKM`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor.Downstream → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.Wolfenstein`; `ParticleAction.Flavor.WolfensteinBar → ParticleAction.Flavor.Wolfenstein`.

### ParticleFlavor.WolfensteinBar

**Action** — Mixing/node amplitude law: The barred Wolfenstein parameters `ρ̄`, `η̄` (the PDG definition), and a tight `A`

Proposed: `ParticleAction.Flavor.WolfensteinBar`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.WolfensteinBar → ParticleAction.Flavor.Wolfenstein`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.WolfensteinBar`; `ParticleAction.Flavor.Values → ParticleAction.Flavor.WolfensteinBar`.

### ParticleFlavor.WolfensteinOctant

**Action** — Mixing/node amplitude law: The octant the supplied mixing angles actually lie in

Proposed: `ParticleAction.Flavor.WolfensteinOctant`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Flavor.WolfensteinOctant → ParticleAction.Flavor.FlavorInvariants`; `ParticleAction.Flavor.WolfensteinOctant → ParticleAction.Flavor.FlavorConstants`.

Incoming: `ParticleAction.Flavor → ParticleAction.Flavor.WolfensteinOctant`; `ParticleAction.Flavor.FalsifiablePredictions → ParticleAction.Flavor.WolfensteinOctant`.

## Specific mixed-content cuts

- AllRootRestoration: retain native root alphabet, operators, price and cheapest-word results in Action; extract required_flux/minimum_density to Transitions so Action need not import TransitionSelection.
- TransferWorkLaw: retain frameCost/pair-work bounds in Action; extract population-policy and RestorationBudget/rate bridge results to Transitions. TransferAmount and the spectral/node-path chain currently inherit these later dependencies.
- DressingInheritance: its rate-calibration/readout application belongs in Transitions; any reusable uniform amplitude/Closure lemma can be factored into an earlier Action helper before reuse.
- RestorationBudget: event flux/density belongs in Transitions; an earlier budget-only helper may be useful, but no second work or queue definition should be introduced.
- The root facade currently exports both ownership groups. Split facade exports rather than pulling Transitions into an Action umbrella. Values is an amplitude/comparison facade, not a mandate to merge rate exports.

No files moved. Report generated by tools/flavor_split_audit.py from source imports and the explicit ownership policy above.
