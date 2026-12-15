# Flavor split audit (no moves)

Current source is `ParticleTransfer` (the user’s former PMFlavor). Baseline `4d6a866c`. The inventory covers every Lean module including the root facade.

Proposed paths are `ParticleAction.Transfer.<module>` / `ParticleTransitions.Transfer.<module>`; nested paths avoid basename collisions such as the existing Values facades. These are proposed import paths, not file or namespace mutations.

Action means mixing matrices, currents/vertices, phase/coherent propagation, node conductance/passages, or work per operation. Transitions means admitted before/product events, population rates, widths, event flux, or rate-calibration readouts. Born/probability algebra alone does not make a module Transitions. Mixed files receive a primary owner and an explicit split warning.

Import-safe means rank-compatible under the current AuditDependencies rules, with every direct importer rewired to the proposed path. It is not a proof of namespace/API/build compatibility. The isolated test keeps all other modules in Flavor; outgoing/incoming lists show the complete proposed partition. Audit harness modules are not ranked as Foundation. Every project import and incoming edge is listed below; Mathlib/Lean imports are omitted because they are ownership-neutral.

Inventory: 84 modules; 78 Action, 6 Transitions.

## Safe isolated moves now

`ParticleTransfer.ExchangeChirality`, `ParticleTransfer.ExchangeConventions`, `ParticleTransfer.FlavorConstants`, `ParticleTransfer.GenerationCurrent`, `ParticleTransfer.GenerationLink`, `ParticleTransfer.HalfTurnMixing`, `ParticleTransfer.InCycleEvent`, `ParticleTransfer.LabelResponseSelection`, `ParticleTransfer.MassTermLaw`, `ParticleTransfer.RefreshLabel`, `ParticleTransfer.SpectralVariance`, `ParticleTransfer.Theta23Wall`, `ParticleTransfer.TickPlacement`, `ParticleTransfer.TransitionSelection`

## Dependency-closed move waves (still audit only)

1. `ParticleTransfer.ExchangeChirality`, `ParticleTransfer.ExchangeConventions`, `ParticleTransfer.FlavorConstants`, `ParticleTransfer.GenerationCurrent`, `ParticleTransfer.GenerationLink`, `ParticleTransfer.HalfTurnMixing`, `ParticleTransfer.InCycleEvent`, `ParticleTransfer.LabelResponseSelection`, `ParticleTransfer.MassTermLaw`, `ParticleTransfer.RefreshLabel`, `ParticleTransfer.SpectralVariance`, `ParticleTransfer.Theta23Wall`, `ParticleTransfer.TickPlacement`, `ParticleTransfer.TransitionSelection`
2. `ParticleTransfer.CKM`, `ParticleTransfer.GenerationPersistence`, `ParticleTransfer.GenerationWeak`, `ParticleTransfer.GoldenGeometry`, `ParticleTransfer.OrientationDoublet`, `ParticleTransfer.SelectionSymmetry`, `ParticleTransfer.TransferGraph`
3. `ParticleTransfer.CKMDressing`, `ParticleTransfer.CPPhases`, `ParticleTransfer.EventTransfer`, `ParticleTransfer.FlavorTransition`, `ParticleTransfer.JarlskogReview`, `ParticleTransfer.PromotionPath`, `ParticleTransfer.SixHundredCell`, `ParticleTransfer.TriangleAngles`, `ParticleTransfer.UnitarityTriangle`, `ParticleTransfer.VubSeriesPath`, `ParticleTransfer.Wolfenstein`
4. `ParticleTransfer.CKMClosure`, `ParticleTransfer.DressingChannels`, `ParticleTransfer.KronSeries`, `ParticleTransfer.Mixing`, `ParticleTransfer.PMNS`, `ParticleTransfer.TriangleGamma`, `ParticleTransfer.WolfensteinBar`
5. `ParticleTransfer.Downstream`, `ParticleTransfer.DressingEvent`, `ParticleTransfer.FlavorCurrent`, `ParticleTransfer.FlavorInvariants`, `ParticleTransfer.HalfTurnAperture`, `ParticleTransfer.InclusiveWidth`, `ParticleTransfer.PMNSIntervals`, `ParticleTransfer.TransferAmplitude`
6. `ParticleTransfer.CabibboDressing`, `ParticleTransfer.ConductionRule`, `ParticleTransfer.DressingInheritance`, `ParticleTransfer.GenerationBreaking`, `ParticleTransfer.MassMixing`, `ParticleTransfer.NativeFlavorCurrent`, `ParticleTransfer.PMNSGeometry`, `ParticleTransfer.WolfensteinOctant`
7. `ParticleTransfer.NativeFlavorPropagation`, `ParticleTransfer.NativeMassBasis`, `ParticleTransfer.ReferenceFlavor`, `ParticleTransfer.Values`, `ParticleTransfer.WeakCurrentBridge`
8. `ParticleTransfer.LightFlavorPreparation`, `ParticleTransfer.ReferenceSelection`, `ParticleTransfer.ReferenceSpectrum`
9. `ParticleTransfer.LabelOrderComparison`, `ParticleTransfer.LabelStationarity`, `ParticleTransfer.NativeReferenceFreedom`
10. `ParticleTransfer.ReferenceSafeRestoration`, `ParticleTransfer.RelativeFrameCost`
11. `ParticleTransfer.RootRepairSelection`
12. `ParticleTransfer.RestorationBudget`

70 modules are import-safe in these waves; 14 remain blocked. No wave was executed.

## Boundaries violated by the complete proposed partition

- `ParticleAction.Transfer → ParticleTransitions.Transfer.DressingInheritance`
- `ParticleAction.Transfer → ParticleTransitions.Transfer.FlavorTransition`
- `ParticleAction.Transfer → ParticleTransitions.Transfer.GenerationPersistence`
- `ParticleAction.Transfer → ParticleTransitions.Transfer.InclusiveWidth`
- `ParticleAction.Transfer → ParticleTransitions.Transfer.RestorationBudget`
- `ParticleAction.Transfer → ParticleTransitions.Transfer.TransitionSelection`
- `ParticleAction.Transfer.AllRootRestoration → ParticleTransitions.Transfer.TransitionSelection`
- `ParticleAction.Transfer.TransferWorkLaw → ParticleTransitions.Transfer.GenerationPersistence`
- `ParticleAction.Transfer.TransferWorkLaw → ParticleTransitions.Transfer.RestorationBudget`

These direct edges must be split, moved to a genuinely earlier owner, or replaced by a proved earlier API before the complete partition is import-safe. Merely adding back-edge permissions would preserve the architectural problem. Action modules downstream of one of these edges may also remain blocked even if their own immediate edge points to another Action module.

## Every module: primary ownership and exact proposed edges

### ParticleTransfer

**Action** — Mixed umbrella facade: Action ownership proposed, but rate exports must be split before moving.

Proposed: `ParticleAction.Transfer`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer → ParticleAction.Transfer.GenerationCurrent`; `ParticleAction.Transfer → ParticleAction.Transfer.GenerationWeak`; `ParticleAction.Transfer → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer → ParticleAction.Transfer.Mixing`; `ParticleAction.Transfer → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer → ParticleAction.Transfer.FlavorInvariants`; `ParticleAction.Transfer → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer → ParticleAction.Transfer.CKMClosure`; `ParticleAction.Transfer → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer → ParticleAction.Transfer.WolfensteinBar`; `ParticleAction.Transfer → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer → ParticleAction.Transfer.GoldenGeometry`; `ParticleAction.Transfer → ParticleAction.Transfer.SixHundredCell`; `ParticleAction.Transfer → ParticleAction.Transfer.PMNSGeometry`; `ParticleAction.Transfer → ParticleAction.Transfer.UnitarityTriangle`; `ParticleAction.Transfer → ParticleAction.Transfer.JarlskogReview`; `ParticleAction.Transfer → ParticleAction.Transfer.CPPhases`; `ParticleAction.Transfer → ParticleAction.Transfer.TriangleAngles`; `ParticleAction.Transfer → ParticleAction.Transfer.FlavorCurrent`; `ParticleAction.Transfer → ParticleAction.Transfer.MassMixing`; `ParticleAction.Transfer → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer → ParticleAction.Transfer.TriangleGamma`; `ParticleAction.Transfer → ParticleAction.Transfer.PMNSIntervals`; `ParticleAction.Transfer → ParticleAction.Transfer.MassTermLaw`; `ParticleAction.Transfer → ParticleAction.Transfer.GenerationLink`; `ParticleAction.Transfer → ParticleAction.Transfer.GenerationBreaking`; `ParticleAction.Transfer → ParticleTransitions.Transfer.GenerationPersistence`; `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceFlavor`; `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceSpectrum`; `ParticleAction.Transfer → ParticleAction.Transfer.SpectralVariance`; `ParticleAction.Transfer → ParticleAction.Transfer.LabelStationarity`; `ParticleAction.Transfer → ParticleAction.Transfer.NativeFlavorCurrent`; `ParticleAction.Transfer → ParticleAction.Transfer.NativeMassBasis`; `ParticleAction.Transfer → ParticleAction.Transfer.NativeFlavorPropagation`; `ParticleAction.Transfer → ParticleAction.Transfer.LightFlavorPreparation`; `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceSelection`; `ParticleAction.Transfer → ParticleAction.Transfer.NativeReferenceFreedom`; `ParticleAction.Transfer → ParticleAction.Transfer.LabelResponseSelection`; `ParticleAction.Transfer → ParticleAction.Transfer.SelectionSymmetry`; `ParticleAction.Transfer → ParticleTransitions.Transfer.TransitionSelection`; `ParticleAction.Transfer → ParticleAction.Transfer.LabelOrderComparison`; `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceSafeRestoration`; `ParticleAction.Transfer → ParticleAction.Transfer.RootRepairSelection`; `ParticleAction.Transfer → ParticleTransitions.Transfer.RestorationBudget`; `ParticleAction.Transfer → ParticleAction.Transfer.AllRootRestoration`; `ParticleAction.Transfer → ParticleAction.Transfer.LeptonAxisRestriction`; `ParticleAction.Transfer → ParticleAction.Transfer.RelativeFrameCost`; `ParticleAction.Transfer → ParticleAction.Transfer.TransferWorkLaw`; `ParticleAction.Transfer → ParticleAction.Transfer.SpectralGapOrder`; `ParticleAction.Transfer → ParticleAction.Transfer.SubstrateLink`; `ParticleAction.Transfer → ParticleAction.Transfer.ChordBranch`; `ParticleAction.Transfer → ParticleAction.Transfer.FlavorCoherence`; `ParticleAction.Transfer → ParticleAction.Transfer.WolfensteinOctant`; `ParticleAction.Transfer → ParticleAction.Transfer.CabibboDressing`; `ParticleAction.Transfer → E8Constants.ExchangeAxis`; `ParticleAction.Transfer → ParticleAction.Transfer.ExchangeChirality`; `ParticleAction.Transfer → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer → E8Transfer.ReferenceRouting`; `ParticleAction.Transfer → ParticleAction.Transfer.OrientationDoublet`; `ParticleAction.Transfer → ParticleAction.Transfer.EventTransfer`; `ParticleAction.Transfer → ParticleTransitions.Transfer.FlavorTransition`; `ParticleAction.Transfer → ParticleAction.Transfer.RefreshLabel`; `ParticleAction.Transfer → ParticleAction.Transfer.InCycleEvent`; `ParticleAction.Transfer → ParticleAction.Transfer.TransferAmplitude`; `ParticleAction.Transfer → ParticleAction.Transfer.ConductionRule`; `ParticleAction.Transfer → ParticleTransitions.Transfer.InclusiveWidth`; `ParticleAction.Transfer → E8Transfer.NodeElimination`; `ParticleAction.Transfer → ParticleAction.Transfer.DressingChannels`; `ParticleAction.Transfer → ParticleAction.Transfer.DressingEvent`; `ParticleAction.Transfer → ParticleTransitions.Transfer.DressingInheritance`; `ParticleAction.Transfer → ParticleAction.Transfer.HalfTurnMixing`; `ParticleAction.Transfer → ParticleAction.Transfer.VubSeriesPath`; `ParticleAction.Transfer → ParticleAction.Transfer.PromotionPath`; `ParticleAction.Transfer → ParticleAction.Transfer.KronSeries`; `ParticleAction.Transfer → ParticleAction.Transfer.HalfTurnAperture`; `ParticleAction.Transfer → ParticleAction.Transfer.Theta23Wall`; `ParticleAction.Transfer → ParticleAction.Transfer.TransferAmount`; `ParticleAction.Transfer → ParticleAction.Transfer.LinkKronComparison`; `ParticleAction.Transfer → ParticleAction.Transfer.LinkFlux`; `ParticleAction.Transfer → ParticleAction.Transfer.ThirdGenerationMixing`; `ParticleAction.Transfer → ParticleAction.Transfer.TickPlacement`; `ParticleAction.Transfer → ParticleAction.Transfer.WeakCurrentBridge`; `ParticleAction.Transfer → ParticleAction.Transfer.FalsifiablePredictions`; `ParticleAction.Transfer → ParticleAction.Transfer.Downstream`; `ParticleAction.Transfer → ParticleAction.Transfer.Values`; `ParticleAction.Transfer → ParticleAction.Transfer.NodeHopPhase`.

Incoming: `AuditDependencies → ParticleAction.Transfer`; `AuditStrict → ParticleAction.Transfer`.

### ParticleTransfer.AllRootRestoration

**Action** — Native root-word/operator repair and minimum price; terminal flux/density lemmas are mixed.

Proposed: `ParticleAction.Transfer.AllRootRestoration`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.AllRootRestoration → ParticleAction.Transfer.ReferenceSafeRestoration`; `ParticleAction.Transfer.AllRootRestoration → ParticleSubstrate.Interface`; `ParticleAction.Transfer.AllRootRestoration → ParticleTransitions.Transfer.TransitionSelection`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.AllRootRestoration`; `ParticleAction.Transfer.LeptonAxisRestriction → ParticleAction.Transfer.AllRootRestoration`.

### ParticleTransfer.CKM

**Action** — Mixing/node amplitude law: The CKM matrix: unitarity, determinant, Jarlskog invariant and the paper's values

Proposed: `ParticleAction.Transfer.CKM`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.CKM → ParticleAction.NodeLaws`; `ParticleAction.Transfer.CKM → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer.CKM → E8Substrate.Impedance`.

Incoming: `HadronConstants.ChannelShares → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.CKMDressing → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.CPPhases → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.FlavorInvariants → ParticleAction.Transfer.CKM`; `ParticleTransitions.Transfer.FlavorTransition → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.JarlskogReview → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.PromotionPath → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.TriangleAngles → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.UnitarityTriangle → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.VubSeriesPath → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.Wolfenstein → ParticleAction.Transfer.CKM`.

### ParticleTransfer.CKMClosure

**Action** — Mixing/node amplitude law: CKM closure conditional on complete three-generation mass bases

Proposed: `ParticleAction.Transfer.CKMClosure`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.CKMClosure → ParticleAction.Transfer.CKMDressing`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.CKMClosure`; `ParticleTransitions.Transfer.DressingInheritance → ParticleAction.Transfer.CKMClosure`; `ParticleAction.Transfer.FlavorCurrent → ParticleAction.Transfer.CKMClosure`.

### ParticleTransfer.CKMDressing

**Action** — Mixing/node amplitude law: What the 1/516 dressing predicts, and what it needs

Proposed: `ParticleAction.Transfer.CKMDressing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.CKMDressing → ParticleAction.Transfer.CKM`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer.CKMClosure → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer.CabibboDressing → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer.DressingChannels → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer.Mixing → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer.PMNS → ParticleAction.Transfer.CKMDressing`.

### ParticleTransfer.CPPhases

**Action** — Mixing/node amplitude law: The two CP phases, certified

Proposed: `ParticleAction.Transfer.CPPhases`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.CPPhases → ParticleAction.Transfer.CKM`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.CPPhases`; `ParticleAction.Transfer.TriangleGamma → ParticleAction.Transfer.CPPhases`.

### ParticleTransfer.CabibboDressing

**Action** — Mixing/node amplitude law: The Cabibbo dressing constant is a derived invariant expression

Proposed: `ParticleAction.Transfer.CabibboDressing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.CabibboDressing → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer.CabibboDressing → ParticleAction.Transfer.FlavorInvariants`; `ParticleAction.Transfer.CabibboDressing → E8Constants.FlavorDressing`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.CabibboDressing`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.CabibboDressing`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.CabibboDressing`.

### ParticleTransfer.ChordBranch

**Action** — Mixing/node amplitude law: The chord branch is a conditional time window

Proposed: `ParticleAction.Transfer.ChordBranch`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.ChordBranch → ParticleAction.Transfer.SpectralGapOrder`; `ParticleAction.Transfer.ChordBranch → E8Substrate.Impedance`; `ParticleAction.Transfer.ChordBranch → E8Substrate.E8Values`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ChordBranch`; `ParticleAction.Transfer.FlavorCoherence → ParticleAction.Transfer.ChordBranch`.

### ParticleTransfer.ConductionRule

**Action** — Mixing/node amplitude law: One rule for the in-cycle transfer in both sectors

Proposed: `ParticleAction.Transfer.ConductionRule`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.HalfTurnAperture`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.VubSeriesPath`.

Incoming: `HadronSubstrate.EventPassages → ParticleAction.Transfer.ConductionRule`; `ParticleAction.Transfer → ParticleAction.Transfer.ConductionRule`.

### ParticleTransfer.Downstream

**Action** — Mixing/node amplitude law: Downstream handoff: CP violation and its sign (Papers V and VI)

Proposed: `ParticleAction.Transfer.Downstream`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.UnitarityTriangle`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.Downstream`.

### ParticleTransfer.DressingChannels

**Action** — Mixing/node amplitude law: The channels that carry the `1/688`: exactly three, the spatial axes

Proposed: `ParticleAction.Transfer.DressingChannels`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.DressingChannels → ParticleAction.Transfer.CKMDressing`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.DressingChannels`; `ParticleAction.Transfer.DressingEvent → ParticleAction.Transfer.DressingChannels`.

### ParticleTransfer.DressingEvent

**Action** — Mixing/node amplitude law: The dressing loss is an event, so the time axis carries none of it: `1/516`

Proposed: `ParticleAction.Transfer.DressingEvent`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.DressingEvent → E8Constants.VevEvent`; `ParticleAction.Transfer.DressingEvent → ParticleAction.Transfer.DressingChannels`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.DressingEvent`; `ParticleTransitions.Transfer.DressingInheritance → ParticleAction.Transfer.DressingEvent`; `ParticleAction.Transfer.PMNSGeometry → ParticleAction.Transfer.DressingEvent`.

### ParticleTransfer.DressingInheritance

**Transitions** — Rate calibration/outlet readouts; amplitude-inheritance lemmas are mixed content.

Proposed: `ParticleTransitions.Transfer.DressingInheritance`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Transfer.DressingInheritance → ParticleTransitions.ChargedRowReadout`; `ParticleTransitions.Transfer.DressingInheritance → E8Constants.CarrierActions`; `ParticleTransitions.Transfer.DressingInheritance → ParticleAction.Transfer.CKMClosure`; `ParticleTransitions.Transfer.DressingInheritance → ParticleAction.Transfer.DressingEvent`.

Incoming: `ParticleAction.Transfer → ParticleTransitions.Transfer.DressingInheritance`.

### ParticleTransfer.EventTransfer

**Action** — Mixing/node amplitude law: The label changes of one charged-current event

Proposed: `ParticleAction.Transfer.EventTransfer`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.EventTransfer → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.EventTransfer → ParticleAction.Transfer.GenerationWeak`; `ParticleAction.Transfer.EventTransfer → E8Constants.CarrierActions`; `ParticleAction.Transfer.EventTransfer → PersistenceMechanics.RouteCount`; `ParticleAction.Transfer.EventTransfer → PersistenceMechanics.EventCount`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.EventTransfer`.

### ParticleTransfer.ExchangeChirality

**Action** — Mixing/node amplitude law: What separates the two node-crossing mixings: the wall a class sits on

Proposed: `ParticleAction.Transfer.ExchangeChirality`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.ExchangeChirality → ParticleSubstrate.Interface`; `ParticleAction.Transfer.ExchangeChirality → E8Constants.ExchangeAxis`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ExchangeChirality`; `ParticleAction.Transfer.TransferGraph → ParticleAction.Transfer.ExchangeChirality`.

### ParticleTransfer.ExchangeConventions

**Action** — Mixing/node amplitude law: Omitted-class exchanges and aligned E8 keys

Proposed: `ParticleAction.Transfer.ExchangeConventions`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.ExchangeConventions → ParticleAction.TrialityWalk`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.GenerationBreaking → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.LinkFlux → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.OrientationDoublet → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.ReferenceFlavor → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.TransferGraph → ParticleAction.Transfer.ExchangeConventions`.

### ParticleTransfer.FalsifiablePredictions

**Action** — Mixing/node amplitude law: The falsifiable prediction ledger

Proposed: `ParticleAction.Transfer.FalsifiablePredictions`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.WolfensteinOctant`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.CabibboDressing`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.SubstrateLink`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.TransferAmount`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.FalsifiablePredictions`.

### ParticleTransfer.FlavorCoherence

**Action** — Phase windows and restoration predicates, not event widths.

Proposed: `ParticleAction.Transfer.FlavorCoherence`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.FlavorCoherence → ParticleAction.Transfer.ChordBranch`; `ParticleAction.Transfer.FlavorCoherence → PersistenceMechanics.CoherentAction`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.FlavorCoherence`.

### ParticleTransfer.FlavorConstants

**Action** — Mixing/node amplitude law: Flavor constants and numerical enclosures

Proposed: `ParticleAction.Transfer.FlavorConstants`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer.CKM → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer.FlavorInvariants → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer.GoldenGeometry → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer.PMNS → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer.WolfensteinOctant → ParticleAction.Transfer.FlavorConstants`.

### ParticleTransfer.FlavorCurrent

**Action** — Interaction/current matrices and mass-basis mixing vertices, not a width.

Proposed: `ParticleAction.Transfer.FlavorCurrent`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.FlavorCurrent → E8Action.ChargedCurrent`; `ParticleAction.Transfer.FlavorCurrent → ParticleAction.Transfer.CKMClosure`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.FlavorCurrent`; `ParticleAction.Transfer.MassMixing → ParticleAction.Transfer.FlavorCurrent`; `ParticleAction.Transfer.NativeFlavorCurrent → ParticleAction.Transfer.FlavorCurrent`.

### ParticleTransfer.FlavorInvariants

**Action** — Mixing/node amplitude law: The canonical comparison formulas evaluated on substrate invariants

Proposed: `ParticleAction.Transfer.FlavorInvariants`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.FlavorInvariants → E8Substrate.E8Values`; `ParticleAction.Transfer.FlavorInvariants → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.FlavorInvariants → ParticleAction.Transfer.FlavorConstants`; `ParticleAction.Transfer.FlavorInvariants → ParticleAction.Transfer.PMNS`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.FlavorInvariants`; `ParticleAction.Transfer.CabibboDressing → ParticleAction.Transfer.FlavorInvariants`; `ParticleAction.Transfer.PMNSGeometry → ParticleAction.Transfer.FlavorInvariants`; `ParticleAction.Transfer.WolfensteinOctant → ParticleAction.Transfer.FlavorInvariants`.

### ParticleTransfer.FlavorTransition

**Transitions** — Admitted before/product transition and event Born readout.

Proposed: `ParticleTransitions.Transfer.FlavorTransition`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Transfer.FlavorTransition → ParticleAction.NodeRecord`; `ParticleTransitions.Transfer.FlavorTransition → ParticleAction.Transfer.CKM`; `ParticleTransitions.Transfer.FlavorTransition → ParticleTransitions.MuonTransition`.

Incoming: `ParticleAction.Transfer → ParticleTransitions.Transfer.FlavorTransition`.

### ParticleTransfer.GenerationBreaking

**Action** — Mixing/node amplitude law: The reference-only class stabilizer and its conditional link form

Proposed: `ParticleAction.Transfer.GenerationBreaking`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.GenerationBreaking → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.GenerationBreaking → ParticleAction.Transfer.GenerationLink`; `ParticleAction.Transfer.GenerationBreaking → ParticleAction.Transfer.PMNSIntervals`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.GenerationBreaking`; `ParticleAction.Transfer.ReferenceFlavor → ParticleAction.Transfer.GenerationBreaking`.

### ParticleTransfer.GenerationCurrent

**Action** — Mixing/node amplitude law: Generation changes within one convention: a carrier and a glue move, a directed cycle per wall

Proposed: `ParticleAction.Transfer.GenerationCurrent`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.GenerationCurrent → E8Action.GenerationOrientation`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.GenerationCurrent`; `ParticleAction.Transfer.GenerationWeak → ParticleAction.Transfer.GenerationCurrent`.

### ParticleTransfer.GenerationLink

**Action** — Mixing/node amplitude law: The generation update, its symmetric link, and what that selects

Proposed: `ParticleAction.Transfer.GenerationLink`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.GenerationLink → E8Action.GenerationEncoding`; `ParticleAction.Transfer.GenerationLink → E8Action.Generations`; `ParticleAction.Transfer.GenerationLink → E8Substrate.ChannelSymmetry`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.GenerationLink`; `ParticleAction.Transfer.GenerationBreaking → ParticleAction.Transfer.GenerationLink`; `ParticleTransitions.Transfer.GenerationPersistence → ParticleAction.Transfer.GenerationLink`; `ParticleAction.Transfer.SelectionSymmetry → ParticleAction.Transfer.GenerationLink`; `ParticleAction.Transfer.SpectralGapOrder → ParticleAction.Transfer.GenerationLink`; `ParticleAction.Transfer.SubstrateLink → ParticleAction.Transfer.GenerationLink`.

### ParticleTransfer.GenerationPersistence

**Transitions** — Population transfer rates, bounded inflow/outflow and balance.

Proposed: `ParticleTransitions.Transfer.GenerationPersistence`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Transfer.GenerationPersistence → PersistenceMechanics.CapacityPartitioning`; `ParticleTransitions.Transfer.GenerationPersistence → ParticleAction.Transfer.GenerationLink`.

Incoming: `ParticleAction.Transfer → ParticleTransitions.Transfer.GenerationPersistence`; `ParticleAction.Transfer.TransferWorkLaw → ParticleTransitions.Transfer.GenerationPersistence`.

### ParticleTransfer.GenerationWeak

**Action** — Mixing/node amplitude law: Which generation change the charged current's own carrier can make

Proposed: `ParticleAction.Transfer.GenerationWeak`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.GenerationWeak → ParticleAction.Transfer.GenerationCurrent`; `ParticleAction.Transfer.GenerationWeak → E8Constants.CarrierRepresentation`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.GenerationWeak`; `ParticleAction.Transfer.EventTransfer → ParticleAction.Transfer.GenerationWeak`.

### ParticleTransfer.GoldenGeometry

**Action** — Geometric comparison angles, not an event rate.

Proposed: `ParticleAction.Transfer.GoldenGeometry`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.GoldenGeometry → ParticleAction.Transfer.FlavorConstants`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.GoldenGeometry`; `ParticleAction.Transfer.SixHundredCell → ParticleAction.Transfer.GoldenGeometry`.

### ParticleTransfer.HalfTurnAperture

**Action** — Mixing/node amplitude law: `π` as a length and as an aperture: one Ohmic law for every mixing element

Proposed: `ParticleAction.Transfer.HalfTurnAperture`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.HalfTurnAperture → ParticleAction.Transfer.HalfTurnMixing`; `ParticleAction.Transfer.HalfTurnAperture → ParticleAction.Transfer.KronSeries`; `ParticleAction.Transfer.HalfTurnAperture → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.HalfTurnAperture → E8Substrate.CapacityBarbier`; `ParticleAction.Transfer.HalfTurnAperture → ParticleSubstrate.Interface`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.HalfTurnAperture`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.HalfTurnAperture`.

### ParticleTransfer.HalfTurnMixing

**Action** — Mixing/node amplitude law: The in-cycle mixing as a half-turn shared over the type-preserving channels (candidate)

Proposed: `ParticleAction.Transfer.HalfTurnMixing`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.HalfTurnMixing → E8Constants.CarrierRepresentation`.

Incoming: `HadronConstants.ChannelShares → ParticleAction.Transfer.HalfTurnMixing`; `ParticleAction.Transfer → ParticleAction.Transfer.HalfTurnMixing`; `ParticleAction.Transfer.HalfTurnAperture → ParticleAction.Transfer.HalfTurnMixing`.

### ParticleTransfer.InCycleEvent

**Action** — Mixing/node amplitude law: The E8 root word for the in-cycle generation edge

Proposed: `ParticleAction.Transfer.InCycleEvent`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.InCycleEvent → ParticleAction.ControlledGluedRegister`; `ParticleAction.Transfer.InCycleEvent → E8Action.GenerationHistory`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.InCycleEvent`; `ParticleAction.Transfer.OrientationDoublet → ParticleAction.Transfer.InCycleEvent`.

### ParticleTransfer.InclusiveWidth

**Transitions** — Inclusive charged-current width and label-sum readout.

Proposed: `ParticleTransitions.Transfer.InclusiveWidth`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Transfer.InclusiveWidth → ParticleTransitions.InclusiveMixing`; `ParticleTransitions.Transfer.InclusiveWidth → ParticleAction.Transfer.PMNS`.

Incoming: `ParticleAction.Transfer → ParticleTransitions.Transfer.InclusiveWidth`.

### ParticleTransfer.JarlskogReview

**Action** — Mixing/node amplitude law: The two Jarlskog values are different quantities

Proposed: `ParticleAction.Transfer.JarlskogReview`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.JarlskogReview → ParticleAction.Transfer.CKM`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.JarlskogReview`.

### ParticleTransfer.KronSeries

**Action** — Mixing/node amplitude law: Why a node-crossing amplitude is a series admittance: the link is a conserving network

Proposed: `ParticleAction.Transfer.KronSeries`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.KronSeries → ParticleAction.Transfer.VubSeriesPath`; `ParticleAction.Transfer.KronSeries → E8Action.KronReduction`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.KronSeries`; `ParticleAction.Transfer.HalfTurnAperture → ParticleAction.Transfer.KronSeries`; `ParticleAction.Transfer.LinkKronComparison → ParticleAction.Transfer.KronSeries`; `ParticleAction.Transfer.TransferAmplitude → ParticleAction.Transfer.KronSeries`.

### ParticleTransfer.LabelOrderComparison

**Action** — Mixing/node amplitude law: A joint-sector comparison can observe relative flavor mixing

Proposed: `ParticleAction.Transfer.LabelOrderComparison`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.LabelOrderComparison → E8Action.OrderComparison`; `ParticleAction.Transfer.LabelOrderComparison → ParticleAction.Transfer.ReferenceSelection`; `ParticleAction.Transfer.LabelOrderComparison → ParticleAction.Transfer.LabelResponseSelection`; `ParticleAction.Transfer.LabelOrderComparison → ParticleAction.Transfer.NativeFlavorPropagation`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.LabelOrderComparison`; `ParticleAction.Transfer.ReferenceSafeRestoration → ParticleAction.Transfer.LabelOrderComparison`; `ParticleAction.Transfer.RelativeFrameCost → ParticleAction.Transfer.LabelOrderComparison`.

### ParticleTransfer.LabelResponseSelection

**Action** — Unitary comparison overlaps and phase response, not an admitted decay rate.

Proposed: `ParticleAction.Transfer.LabelResponseSelection`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.LabelResponseSelection → E8Action.FlavorEvolution`; `ParticleAction.Transfer.LabelResponseSelection → E8Action.CommonResponse`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.LabelResponseSelection`; `ParticleAction.Transfer.LabelOrderComparison → ParticleAction.Transfer.LabelResponseSelection`.

### ParticleTransfer.LabelStationarity

**Action** — Mixing/node amplitude law: Quantitative stationarity test for the actual flavor Hamiltonian

Proposed: `ParticleAction.Transfer.LabelStationarity`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.LabelStationarity → ParticleAction.Transfer.ReferenceSpectrum`; `ParticleAction.Transfer.LabelStationarity → ParticleAction.Transfer.SpectralVariance`; `ParticleAction.Transfer.LabelStationarity → ParticleAction.Transfer.MassMixing`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.LabelStationarity`.

### ParticleTransfer.LeptonAxisRestriction

**Action** — Mixing/node amplitude law: The lepton-axis event restriction, derived from reference maintenance

Proposed: `ParticleAction.Transfer.LeptonAxisRestriction`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.LeptonAxisRestriction → ParticleAction.Transfer.MassTermLaw`; `ParticleAction.Transfer.LeptonAxisRestriction → ParticleAction.Transfer.AllRootRestoration`; `ParticleAction.Transfer.LeptonAxisRestriction → E8Constants.CarrierActions`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.LeptonAxisRestriction`.

### ParticleTransfer.LightFlavorPreparation

**Action** — Mixing/node amplitude law: An orthonormal family of the three actual light branches exists

Proposed: `ParticleAction.Transfer.LightFlavorPreparation`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.LightFlavorPreparation → E8Action.ControllerHamiltonian`; `ParticleAction.Transfer.LightFlavorPreparation → ParticleAction.Transfer.NativeFlavorPropagation`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.LightFlavorPreparation`.

### ParticleTransfer.LinkFlux

**Action** — Mixing/node amplitude law: Where a CP phase can sit on the incidence network: one flux per sector

Proposed: `ParticleAction.Transfer.LinkFlux`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.LinkFlux → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.LinkFlux → ParticleAction.Transfer.LinkKronComparison`; `ParticleAction.Transfer.LinkFlux → ParticleSubstrate.Interface`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.LinkFlux`; `ParticleAction.Transfer.NodeHopPhase → ParticleAction.Transfer.LinkFlux`; `ParticleAction.Transfer.ThirdGenerationMixing → ParticleAction.Transfer.LinkFlux`.

### ParticleTransfer.LinkKronComparison

**Action** — Mixing/node amplitude law: The admittance network is the Kron reduction of the generation–class incidence

Proposed: `ParticleAction.Transfer.LinkKronComparison`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.LinkKronComparison → ParticleAction.Transfer.SubstrateLink`; `ParticleAction.Transfer.LinkKronComparison → ParticleAction.Transfer.KronSeries`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.LinkKronComparison`; `ParticleAction.Transfer.LinkFlux → ParticleAction.Transfer.LinkKronComparison`.

### ParticleTransfer.MassMixing

**Action** — Mixing/node amplitude law: Freedom in supplied spectral frames

Proposed: `ParticleAction.Transfer.MassMixing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.MassMixing → E8Action.FlavorEvolution`; `ParticleAction.Transfer.MassMixing → ParticleAction.Transfer.FlavorCurrent`; `ParticleAction.Transfer.MassMixing → E8Constants.HermitianMass`; `ParticleAction.Transfer.MassMixing → E8Action.WallExchange`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.MassMixing`; `ParticleAction.Transfer.LabelStationarity → ParticleAction.Transfer.MassMixing`; `ParticleAction.Transfer.NativeFlavorPropagation → ParticleAction.Transfer.MassMixing`; `ParticleAction.Transfer.NativeMassBasis → ParticleAction.Transfer.MassMixing`.

### ParticleTransfer.MassTermLaw

**Action** — Mixing/node amplitude law: Which neutrino mass terms the hypercharge law and Economy allow

Proposed: `ParticleAction.Transfer.MassTermLaw`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.MassTermLaw → E8Constants.Hypercharge`; `ParticleAction.Transfer.MassTermLaw → E8Constants.CarrierRepresentation`; `ParticleAction.Transfer.MassTermLaw → ParticleSubstrate.Interface`; `ParticleAction.Transfer.MassTermLaw → E8Substrate.ChannelSymmetry`; `ParticleAction.Transfer.MassTermLaw → E8Constants.SectorObligations`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.MassTermLaw`; `ParticleAction.Transfer.LeptonAxisRestriction → ParticleAction.Transfer.MassTermLaw`.

### ParticleTransfer.Mixing

**Action** — Amplitude normalization and dressing probabilities; no physical time/rate selection.

Proposed: `ParticleAction.Transfer.Mixing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.Mixing → E8Action.CommonResponse`; `ParticleAction.Transfer.Mixing → ParticleAction.Transfer.CKMDressing`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.Mixing`.

### ParticleTransfer.NativeFlavorCurrent

**Action** — Spin/flavor current conjugation and amplitude matrices.

Proposed: `ParticleAction.Transfer.NativeFlavorCurrent`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.NativeFlavorCurrent → E8Action.FlavorWallReduction`; `ParticleAction.Transfer.NativeFlavorCurrent → ParticleAction.Transfer.FlavorCurrent`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.NativeFlavorCurrent`; `ParticleAction.Transfer.NativeMassBasis → ParticleAction.Transfer.NativeFlavorCurrent`; `ParticleAction.Transfer.WeakCurrentBridge → ParticleAction.Transfer.NativeFlavorCurrent`.

### ParticleTransfer.NativeFlavorPropagation

**Action** — Unitary light-branch propagation and supplied spectral mixing frames.

Proposed: `ParticleAction.Transfer.NativeFlavorPropagation`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.NativeFlavorPropagation → E8Action.FlavorWallReduction`; `ParticleAction.Transfer.NativeFlavorPropagation → E8Action.FlavorEvolution`; `ParticleAction.Transfer.NativeFlavorPropagation → ParticleAction.Transfer.MassMixing`; `ParticleAction.Transfer.NativeFlavorPropagation → E8Action.IsometricDynamics`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.NativeFlavorPropagation`; `ParticleAction.Transfer.LabelOrderComparison → ParticleAction.Transfer.NativeFlavorPropagation`; `ParticleAction.Transfer.LightFlavorPreparation → ParticleAction.Transfer.NativeFlavorPropagation`.

### ParticleTransfer.NativeMassBasis

**Action** — Native current expressed in the mass basis.

Proposed: `ParticleAction.Transfer.NativeMassBasis`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.NativeMassBasis → ParticleAction.Transfer.NativeFlavorCurrent`; `ParticleAction.Transfer.NativeMassBasis → ParticleAction.Transfer.MassMixing`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.NativeMassBasis`; `ParticleAction.Transfer.ReferenceSelection → ParticleAction.Transfer.NativeMassBasis`.

### ParticleTransfer.NativeReferenceFreedom

**Action** — Mixing/node amplitude law: The same native reference eigenstate survives distinct flavor links

Proposed: `ParticleAction.Transfer.NativeReferenceFreedom`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.NativeReferenceFreedom → ParticleAction.Transfer.ReferenceSelection`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.NativeReferenceFreedom`.

### ParticleTransfer.NodeHopPhase

**Action** — Mixing/node amplitude law: Testing a temporal phase for a node hop

Proposed: `ParticleAction.Transfer.NodeHopPhase`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.NodeHopPhase → PersistenceMechanics.InformationTransfer`; `ParticleAction.Transfer.NodeHopPhase → ParticleAction.Transfer.LinkFlux`; `ParticleAction.Transfer.NodeHopPhase → E8Transfer.WallHopPhase`; `ParticleAction.Transfer.NodeHopPhase → E8Action.ConfinedCarrier`; `ParticleAction.Transfer.NodeHopPhase → ParticleSubstrate.AlignedSpinLift`; `ParticleAction.Transfer.NodeHopPhase → ParticleAction.ChannelPlacement`; `ParticleAction.Transfer.NodeHopPhase → E8Constants.ExchangeAxis`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.NodeHopPhase`.

### ParticleTransfer.OrientationDoublet

**Action** — Mixing/node amplitude law: Coordinate orientation and the retained bank

Proposed: `ParticleAction.Transfer.OrientationDoublet`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.OrientationDoublet → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.OrientationDoublet → ParticleAction.Transfer.InCycleEvent`; `ParticleAction.Transfer.OrientationDoublet → ParticleAction.RefreshMap`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.OrientationDoublet`.

### ParticleTransfer.PMNS

**Action** — Lepton mixing matrix/angle comparison formulas.

Proposed: `ParticleAction.Transfer.PMNS`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.PMNS → ParticleAction.Transfer.CKMDressing`; `ParticleAction.Transfer.PMNS → ParticleAction.Transfer.FlavorConstants`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.FlavorInvariants → ParticleAction.Transfer.PMNS`; `ParticleTransitions.Transfer.InclusiveWidth → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.PMNSGeometry → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.PMNSIntervals → ParticleAction.Transfer.PMNS`.

### ParticleTransfer.PMNSGeometry

**Action** — Mixing/node amplitude law: The reactor angle as a node conductance into the spatial axes

Proposed: `ParticleAction.Transfer.PMNSGeometry`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.PMNSGeometry → ParticleAction.Transfer.PMNS`; `ParticleAction.Transfer.PMNSGeometry → ParticleAction.Transfer.FlavorInvariants`; `ParticleAction.Transfer.PMNSGeometry → E8Action.ChiralityConvention`; `ParticleAction.Transfer.PMNSGeometry → ParticleAction.Transfer.DressingEvent`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.PMNSGeometry`.

### ParticleTransfer.PMNSIntervals

**Action** — Certified intervals for supplied lepton mixing formulas.

Proposed: `ParticleAction.Transfer.PMNSIntervals`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.PMNSIntervals → ParticleAction.Transfer.PMNS`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.PMNSIntervals`; `ParticleAction.Transfer.GenerationBreaking → ParticleAction.Transfer.PMNSIntervals`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.PMNSIntervals`.

### ParticleTransfer.PromotionPath

**Action** — Mixing/node amplitude law: `|V_cb|` as the promotion path: a one-cell envelope through a leg whose covering is saved

Proposed: `ParticleAction.Transfer.PromotionPath`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.PromotionPath → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.PromotionPath → E8Substrate.E8Values`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.PromotionPath`.

### ParticleTransfer.ReferenceFlavor

**Action** — Mixing/node amplitude law: A conditional reference-pair balance

Proposed: `ParticleAction.Transfer.ReferenceFlavor`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.ReferenceFlavor → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.ReferenceFlavor → E8Constants.OnShell`; `ParticleAction.Transfer.ReferenceFlavor → ParticleAction.Transfer.GenerationBreaking`; `ParticleAction.Transfer.ReferenceFlavor → PersistenceMechanics.SelectionSymmetry`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceFlavor`; `ParticleAction.Transfer.ReferenceSelection → ParticleAction.Transfer.ReferenceFlavor`; `ParticleAction.Transfer.ReferenceSpectrum → ParticleAction.Transfer.ReferenceFlavor`.

### ParticleTransfer.ReferenceSafeRestoration

**Action** — Mixing/node amplitude law: An executable reference-preserving order repair and its minimum ledger

Proposed: `ParticleAction.Transfer.ReferenceSafeRestoration`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.ReferenceSafeRestoration → E8Action.OrderRestoration`; `ParticleAction.Transfer.ReferenceSafeRestoration → E8Action.Machine.RootOrderComparison`; `ParticleAction.Transfer.ReferenceSafeRestoration → ParticleAction.Transfer.LabelOrderComparison`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceSafeRestoration`; `ParticleAction.Transfer.AllRootRestoration → ParticleAction.Transfer.ReferenceSafeRestoration`; `ParticleAction.Transfer.RootRepairSelection → ParticleAction.Transfer.ReferenceSafeRestoration`.

### ParticleTransfer.ReferenceSelection

**Action** — Mixing/node amplitude law: What a persistent reference leaves available to a selection law

Proposed: `ParticleAction.Transfer.ReferenceSelection`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.ReferenceSelection → ParticleAction.Transfer.NativeMassBasis`; `ParticleAction.Transfer.ReferenceSelection → ParticleAction.Transfer.ReferenceFlavor`; `ParticleAction.Transfer.ReferenceSelection → E8Action.FlavorEvolution`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceSelection`; `ParticleAction.Transfer.LabelOrderComparison → ParticleAction.Transfer.ReferenceSelection`; `ParticleAction.Transfer.NativeReferenceFreedom → ParticleAction.Transfer.ReferenceSelection`; `ParticleAction.Transfer.RelativeFrameCost → ParticleAction.Transfer.ReferenceSelection`.

### ParticleTransfer.ReferenceSpectrum

**Action** — Mixing/node amplitude law: The PMNS rows are not stationary references

Proposed: `ParticleAction.Transfer.ReferenceSpectrum`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.ReferenceSpectrum → ParticleAction.Transfer.ReferenceFlavor`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ReferenceSpectrum`; `ParticleAction.Transfer.LabelStationarity → ParticleAction.Transfer.ReferenceSpectrum`.

### ParticleTransfer.RefreshLabel

**Action** — Mixing/node amplitude law: The weak refresh keeps the label

Proposed: `ParticleAction.Transfer.RefreshLabel`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.RefreshLabel → E8Constants.CarrierActions`; `ParticleAction.Transfer.RefreshLabel → E8Action.SignFlip`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.RefreshLabel`.

### ParticleTransfer.RelativeFrameCost

**Action** — Mixing/node amplitude law: A cost that prices relative sector frames by spectral gap

Proposed: `ParticleAction.Transfer.RelativeFrameCost`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.RelativeFrameCost → ParticleAction.Transfer.SelectionSymmetry`; `ParticleAction.Transfer.RelativeFrameCost → ParticleAction.Transfer.LabelOrderComparison`; `ParticleAction.Transfer.RelativeFrameCost → ParticleAction.Transfer.ReferenceSelection`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.RelativeFrameCost`; `ParticleAction.Transfer.TransferAmount → ParticleAction.Transfer.RelativeFrameCost`; `ParticleAction.Transfer.TransferWorkLaw → ParticleAction.Transfer.RelativeFrameCost`.

### ParticleTransfer.RestorationBudget

**Transitions** — Repair capacity, minimum event flux and density; mixed work-budget core.

Proposed: `ParticleTransitions.Transfer.RestorationBudget`. Isolated move now: **blocked**.

Outgoing: `ParticleTransitions.Transfer.RestorationBudget → ParticleAction.Transfer.RootRepairSelection`; `ParticleTransitions.Transfer.RestorationBudget → ParticleTransitions.Transfer.TransitionSelection`.

Incoming: `ParticleAction.Transfer → ParticleTransitions.Transfer.RestorationBudget`; `ParticleAction.Transfer.TransferWorkLaw → ParticleTransitions.Transfer.RestorationBudget`.

### ParticleTransfer.RootRepairSelection

**Action** — Minimum native repair word/action and conditional persistence selection.

Proposed: `ParticleAction.Transfer.RootRepairSelection`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.RootRepairSelection → ParticleAction.Transfer.ReferenceSafeRestoration`; `ParticleAction.Transfer.RootRepairSelection → ParticleSubstrate.Interface`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.RootRepairSelection`; `ParticleTransitions.Transfer.RestorationBudget → ParticleAction.Transfer.RootRepairSelection`.

### ParticleTransfer.SelectionSymmetry

**Action** — Mixing/node amplitude law: A unique optimum must inherit the symmetries of its admissible cost

Proposed: `ParticleAction.Transfer.SelectionSymmetry`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.SelectionSymmetry → ParticleAction.Transfer.GenerationLink`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.SelectionSymmetry`; `ParticleAction.Transfer.RelativeFrameCost → ParticleAction.Transfer.SelectionSymmetry`.

### ParticleTransfer.SixHundredCell

**Action** — Finite geometry supplying candidate mixing angles.

Proposed: `ParticleAction.Transfer.SixHundredCell`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.SixHundredCell → ParticleAction.Transfer.GoldenGeometry`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.SixHundredCell`.

### ParticleTransfer.SpectralGapOrder

**Action** — Mixing/node amplitude law: The three pair gaps are ordered by the spectrum, not free

Proposed: `ParticleAction.Transfer.SpectralGapOrder`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.SpectralGapOrder → ParticleAction.Transfer.TransferWorkLaw`; `ParticleAction.Transfer.SpectralGapOrder → E8Action.FlavorEvolution`; `ParticleAction.Transfer.SpectralGapOrder → ParticleAction.Transfer.GenerationLink`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.SpectralGapOrder`; `ParticleAction.Transfer.ChordBranch → ParticleAction.Transfer.SpectralGapOrder`; `ParticleAction.Transfer.SubstrateLink → ParticleAction.Transfer.SpectralGapOrder`.

### ParticleTransfer.SpectralVariance

**Action** — Mixing/node amplitude law: The minimum stationarity residual of three spectral components

Proposed: `ParticleAction.Transfer.SpectralVariance`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.SpectralVariance`; `ParticleAction.Transfer.LabelStationarity → ParticleAction.Transfer.SpectralVariance`.

### ParticleTransfer.SubstrateLink

**Action** — Mixing/node amplitude law: A link derived from the substrate, not postulated

Proposed: `ParticleAction.Transfer.SubstrateLink`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.SubstrateLink → ParticleAction.Transfer.GenerationLink`; `ParticleAction.Transfer.SubstrateLink → ParticleAction.Transfer.SpectralGapOrder`.

Incoming: `PMAtoms.LinkModes → ParticleAction.Transfer.SubstrateLink`; `ParticleAction.Transfer → ParticleAction.Transfer.SubstrateLink`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.SubstrateLink`; `ParticleAction.Transfer.LinkKronComparison → ParticleAction.Transfer.SubstrateLink`.

### ParticleTransfer.Theta23Wall

**Action** — Mixing/node amplitude law: What a `θ₂₃` construction must supply: a common wall factor cancels

Proposed: `ParticleAction.Transfer.Theta23Wall`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.Theta23Wall`.

### ParticleTransfer.ThirdGenerationMixing

**Action** — Mixing/node amplitude law: A conserving network does not mix its heaviest generation

Proposed: `ParticleAction.Transfer.ThirdGenerationMixing`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.ThirdGenerationMixing → ParticleAction.Transfer.LinkFlux`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.ThirdGenerationMixing`.

### ParticleTransfer.TickPlacement

**Action** — Mixing/node amplitude law: Where in the tick an insertion sits does not change its light-mode element

Proposed: `ParticleAction.Transfer.TickPlacement`. Isolated move now: **import-safe**.

Outgoing: `ParticleAction.Transfer.TickPlacement → E8Constants.ExchangeAxis`; `ParticleAction.Transfer.TickPlacement → E8Action.LabelInsertion`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.TickPlacement`.

### ParticleTransfer.TransferAmount

**Action** — Positive amplitude-transfer work and zero-work no-transfer criterion (mixed dependencies).

Proposed: `ParticleAction.Transfer.TransferAmount`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.TransferAmount → ParticleAction.Transfer.TransferWorkLaw`; `ParticleAction.Transfer.TransferAmount → ParticleAction.Transfer.RelativeFrameCost`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.TransferAmount`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.TransferAmount`.

### ParticleTransfer.TransferAmplitude

**Action** — Mixing/node amplitude law: Amplitude rules for the node-crossing transfers

Proposed: `ParticleAction.Transfer.TransferAmplitude`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.TransferAmplitude → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.TransferAmplitude → ParticleAction.Transfer.VubSeriesPath`; `ParticleAction.Transfer.TransferAmplitude → ParticleAction.Transfer.KronSeries`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.TransferAmplitude`.

### ParticleTransfer.TransferGraph

**Action** — Mixing/node amplitude law: The label state transfers on E8 and their types

Proposed: `ParticleAction.Transfer.TransferGraph`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.TransferGraph → ParticleAction.NodeBoundary`; `ParticleAction.Transfer.TransferGraph → ParticleAction.Transfer.ExchangeConventions`; `ParticleAction.Transfer.TransferGraph → ParticleAction.Transfer.ExchangeChirality`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.EventTransfer → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.HalfTurnAperture → ParticleAction.Transfer.TransferGraph`; `ParticleAction.Transfer.TransferAmplitude → ParticleAction.Transfer.TransferGraph`.

### ParticleTransfer.TransferWorkLaw

**Action** — Spectral work per transfer and pair choice; imports rate/budget bridges (mixed).

Proposed: `ParticleAction.Transfer.TransferWorkLaw`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.TransferWorkLaw → ParticleAction.Transfer.RelativeFrameCost`; `ParticleAction.Transfer.TransferWorkLaw → ParticleTransitions.Transfer.GenerationPersistence`; `ParticleAction.Transfer.TransferWorkLaw → ParticleTransitions.Transfer.RestorationBudget`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.TransferWorkLaw`; `ParticleAction.Transfer.SpectralGapOrder → ParticleAction.Transfer.TransferWorkLaw`; `ParticleAction.Transfer.TransferAmount → ParticleAction.Transfer.TransferWorkLaw`.

### ParticleTransfer.TransitionSelection

**Transitions** — Required-work constraints on flux and dissipation/rate minima.

Proposed: `ParticleTransitions.Transfer.TransitionSelection`. Isolated move now: **import-safe**.

Outgoing: none.

Incoming: `ParticleAction.Transfer → ParticleTransitions.Transfer.TransitionSelection`; `ParticleAction.Transfer.AllRootRestoration → ParticleTransitions.Transfer.TransitionSelection`; `ParticleTransitions.Transfer.RestorationBudget → ParticleTransitions.Transfer.TransitionSelection`.

### ParticleTransfer.TriangleAngles

**Action** — Mixing/node amplitude law: `sin 2β`, `|V_td|` and `|V_ts|` of the geometric CKM matrix, certified

Proposed: `ParticleAction.Transfer.TriangleAngles`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.TriangleAngles → ParticleAction.Transfer.CKM`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.TriangleAngles`; `ParticleAction.Transfer.TriangleGamma → ParticleAction.Transfer.TriangleAngles`.

### ParticleTransfer.TriangleGamma

**Action** — Certified CKM triangle-angle comparison.

Proposed: `ParticleAction.Transfer.TriangleGamma`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.TriangleGamma → ParticleAction.Transfer.TriangleAngles`; `ParticleAction.Transfer.TriangleGamma → ParticleAction.Transfer.CPPhases`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.TriangleGamma`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.TriangleGamma`.

### ParticleTransfer.UnitarityTriangle

**Action** — Mixing/node amplitude law: Every unitarity triangle has area |J|/2

Proposed: `ParticleAction.Transfer.UnitarityTriangle`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.UnitarityTriangle → ParticleAction.Transfer.CKM`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.UnitarityTriangle`; `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.UnitarityTriangle`.

### ParticleTransfer.Values

**Action** — Mixing-value facade; keep rate exports separate if added.

Proposed: `ParticleAction.Transfer.Values`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.Values → E8Substrate.E8Values`; `ParticleAction.Transfer.Values → E8Action.TextureZero`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.CabibboDressing`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.PMNSIntervals`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.TriangleGamma`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.WolfensteinBar`.

Incoming: `HadronTransitions.ChargedCurrentRate → ParticleAction.Transfer.Values`; `HadronTransitions.KaonPionRatio → ParticleAction.Transfer.Values`; `HadronTransitions.KaonWidth → ParticleAction.Transfer.Values`; `HadronTransitions.NeutronContinuum → ParticleAction.Transfer.Values`; `HadronTransitions.TauHadronic → ParticleAction.Transfer.Values`; `PMCosmology.Primordial → ParticleAction.Transfer.Values`; `ParticleAction.Transfer → ParticleAction.Transfer.Values`.

### ParticleTransfer.VubSeriesPath

**Action** — Mixing/node amplitude law: `|V_ub|` as the admittance of a two-leg series path

Proposed: `ParticleAction.Transfer.VubSeriesPath`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.VubSeriesPath → ParticleAction.Transfer.CKM`; `ParticleAction.Transfer.VubSeriesPath → E8Transfer.NodeElimination`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.VubSeriesPath`; `ParticleAction.Transfer.ConductionRule → ParticleAction.Transfer.VubSeriesPath`; `ParticleAction.Transfer.KronSeries → ParticleAction.Transfer.VubSeriesPath`; `ParticleAction.Transfer.TransferAmplitude → ParticleAction.Transfer.VubSeriesPath`.

### ParticleTransfer.WeakCurrentBridge

**Action** — Mixing/node amplitude law: The native flavor current *is* the Paper-II V−A chiral current

Proposed: `ParticleAction.Transfer.WeakCurrentBridge`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.WeakCurrentBridge → ParticleAction.Transfer.NativeFlavorCurrent`; `ParticleAction.Transfer.WeakCurrentBridge → E8Action.WeakVertex`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.WeakCurrentBridge`.

### ParticleTransfer.Wolfenstein

**Action** — Mixing/node amplitude law: Wolfenstein parameters of the geometric CKM matrix

Proposed: `ParticleAction.Transfer.Wolfenstein`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.Wolfenstein → ParticleAction.Transfer.CKM`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer.Downstream → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.Wolfenstein`; `ParticleAction.Transfer.WolfensteinBar → ParticleAction.Transfer.Wolfenstein`.

### ParticleTransfer.WolfensteinBar

**Action** — Mixing/node amplitude law: The barred Wolfenstein parameters `ρ̄`, `η̄` (the PDG definition), and a tight `A`

Proposed: `ParticleAction.Transfer.WolfensteinBar`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.WolfensteinBar → ParticleAction.Transfer.Wolfenstein`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.WolfensteinBar`; `ParticleAction.Transfer.Values → ParticleAction.Transfer.WolfensteinBar`.

### ParticleTransfer.WolfensteinOctant

**Action** — Mixing/node amplitude law: The octant the supplied mixing angles actually lie in

Proposed: `ParticleAction.Transfer.WolfensteinOctant`. Isolated move now: **blocked**.

Outgoing: `ParticleAction.Transfer.WolfensteinOctant → ParticleAction.Transfer.FlavorInvariants`; `ParticleAction.Transfer.WolfensteinOctant → ParticleAction.Transfer.FlavorConstants`.

Incoming: `ParticleAction.Transfer → ParticleAction.Transfer.WolfensteinOctant`; `ParticleAction.Transfer.FalsifiablePredictions → ParticleAction.Transfer.WolfensteinOctant`.

## Specific mixed-content cuts

- AllRootRestoration: retain native root alphabet, operators, price and cheapest-word results in Action; extract required_flux/minimum_density to Transitions so Action need not import TransitionSelection.
- TransferWorkLaw: retain frameCost/pair-work bounds in Action; extract population-policy and RestorationBudget/rate bridge results to Transitions. TransferAmount and the spectral/node-path chain currently inherit these later dependencies.
- DressingInheritance: its rate-calibration/readout application belongs in Transitions; any reusable uniform amplitude/Closure lemma can be factored into an earlier Action helper before reuse.
- RestorationBudget: event flux/density belongs in Transitions; an earlier budget-only helper may be useful, but no second work or queue definition should be introduced.
- The root facade currently exports both ownership groups. Split facade exports rather than pulling Transitions into an Action umbrella. Values is an amplitude/comparison facade, not a mandate to merge rate exports.

No files moved. Report generated by tools/flavor_split_audit.py from source imports and the explicit ownership policy above.
