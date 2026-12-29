# PMAtoms — overview of checked results

The map of what the atomic/composite extension proves. Open work is in
[`TODO.md`](TODO.md); build instructions are in
[`README.md`](README.md). Sources are under `PMAtoms/`, imported by
`PMAtoms.lean`.

The nuclear spin term remains open. `HadronTransfer.PionSpin.split_iff` rules out splitting the pn triplet and singlet by the direction average of one pion with equal component weights. Unequal ranges, the directional tensor and short-range physics need a nuclear calculation.

## One electron and a stationary proton

`HeldHydrogen.spectrum` gives both directions for the reduced radial wave without angular momentum. It vanishes at zero and infinity exactly at κ = g/n for a nonzero solution and a positive integer n. Two mean value estimates control the slope. Unless the derivative chain stops, a high derivative after rescaling would have an impossible interior extremum. Running the recurrence backwards builds every allowed level.

`ground_unique` gives r exp(−gr) up to normalization. The radial probability peaks at 1/g. For g = αm the leading kinetic energy reading gives the existing Bohr radius, Rydberg energy and levels (`radius`, `rydberg`, `levels`). With the full bill in electron units, g = αw and κ² = 1−w² give w = 1/√(1+α²/n²). The first-order binding agrees. `full_error` isolates the order α⁴ difference. Spin and the square of the pull are missing at that order. Neither calculation includes recoil.

## Hierarchy

```
elementary protocols (ParticleAction)
        │  three colour-axis protocols
        ▼
     Nucleon            (uud / udd, Q = +1 / 0, B = 1)   [HadronSubstrate]
        │  Z protons + N neutrons
        ▼
     Nucleus            ((Z,N), decay channels, persistence)
        │  electrons = Z for a neutral atom
        ▼
      Atom / Shells     (2n² capacities, hydrogen readouts)
        │  hazards / channels
        ▼
     Rates.meanLife     (τ = 1/λ for positive λ)
```

The nucleus and atom interfaces use the tier-indexed `ClosedHold` regulation once they state
`Closes` (`ClosedHold.regulates_forced`).

## The nucleus and the atom as three nested systems

Each level of the tower is a `PersistenceMechanics.Execution.CompositeExecution`: parts, a
binding, an interface and the record of the whole. The interface obeys Paper III's three nested
rules (`CapacityPartitioning`, `ReversibleEncoding`, `ImpedanceMatching`). Each rule is one
subsystem. HadronSubstrate reads the nucleon this way (`NucleonInterface`); ParticleConstants reads the fermion rows
this way (A, B, C). This library reads the nucleus and the atom the same way.

| Level | Parts | Composite | Labels | Boundary |
| --- | --- | --- | --- | --- |
| Nucleon (HadronSubstrate) | 3 quark records | `NucleonInterface.nucleon` | colour, up to shift | no colour flux |
| Nucleus | `A = Z + N` nucleon records | `NucleusInterface.nucleus` | charge, absolute; total `Z` (`nuclide_charge`) | flux on every shell if `Z ≠ 0` (`charged_nucleus_shells_carry`); matched (`matched_admissible`) |
| Atom | the nucleus record and `Z` electrons | `AtomInterface.atom` (hydrogen is `Z = 1`) | charge, absolute (`atom_labels`) | neutral, no flux (`atom_neutral`, `atom_admissible`) |

**Nucleus subsystems.**

| Subsystem | Rule | Terms already in the library | Status |
| --- | --- | --- | --- |
| N1 Link packing | 1 Capacity Partitioning | link counts and coordination (`NuclearCoordination`, `NuclearPacking3D`, degree cap 4); alpha closures `Δ/D` (`TwoLedger`, `alphaCount_eq_budget`); shell closures (`NuclearShells`, `ShellSystem`) | weights are model identifications (below) |
| N2 Isospin record | 2 Reversible Encoding | `pp/pn/nn` link weights `πD ± σ/2` (`LinkWeights`; `σ/2` is the neutron's boundary term); pairing (odd-A `3/4`) | the `πD` weight is the covering (`coveringWeight_eq_covering`) |
| N3 Charge boundary | 3 Impedance Matching | the charge term (`TwoLedger.chargeTerm`, `NuclearFolding.e8ChargeCoupling = πD/(2σ)`) | coefficient open (TODO) |
| The whole | six pillars | decays and exits (`NuclearDecay`, `PersistenceSelection`) | rates open |

**Atom subsystems.**

| Subsystem | Rule | Terms already in the library | Status |
| --- | --- | --- | --- |
| A1 Shell capacity | 1 Capacity Partitioning | `2n²`, `2(2l+1)` (`Shells`); the Pauli cloud (`ElectronCloud`); the fill (`Aufbau`) | the fill order is open (TODO) |
| A2 Configuration record | 2 Reversible Encoding | labels relative to the nucleus (`atom_labels`); the spin record (`HundRule`, `PairStates`) | derived for Z = 1–54 except four Aufbau exceptions |
| A3 Neutral boundary | 3 Impedance Matching | no flux out (`atom_neutral`); the binding ladder `−R/n²` (`Hydrogen`); the contact share of a spin flip (`Hyperfine`) | screening is open (TODO) |
| The whole | six pillars | `AtomSystem`, `PeriodicTable` | |

The binding's overhead, capacity, Protocol and whole are inputs at every level; the interface
modules fix the structure, not the values.

## Modules

| Module | Checked result | Retained inputs |
| --- | --- | --- |
| `Values` | Re-exports the PMAtoms values used by e8p: nuclear types, hydrogen/cloud values, materials, shell ladder/closures, certified-mass enclosures, alpha/fission/e8 tick values | no new computation |
| `Nucleus` | `Q=Z`, `B=Z+N` as sums of nucleon values (`charge_eq_nucleons`, `baryon_eq_nucleons`); `β⁻`, `β⁺`, capture, `α`, fission conserve `Q`/`B` with lepton number on the lepton side; conservation permits a channel from every `(Z,N) ≠ (0,0)` (`conservation_permits_all`); `Persists` is local minimality of a supplied cost; lower-cost daughters vanish by `PersistenceMechanics.Selection` | binding/cost order, allowed routes and rates |
| `NuclearGraph` | `NucleonLabel`, `LinkType` (`pp/pn/nn`), `completeEdgeCount`; `h3_counts` (0,2,1), `he3_counts` (1,2,0), `he4_counts` (1,4,1); `tetrahedron`/degree cap 4; `bindingComplete` decomposition | link weights, tetrahedron closure, packing |
| `NuclearFolding` | `Folding`, `coulombEnergy`, `coulombEnergy_scale`; `softenedKernel a r = 1/√(r²+a²)` with `softenedKernel_scale`, `softenedKernel_le_inv`; `e8ChargeCoupling = πD/(2σ)`; `sphereCoulomb`. `Folding (A)` positions in `Fin 3`; `dist`; `coulombEnergy`; `dist_scale`; `coulombEnergy_scale : E(λF)=E(F)/λ`; `coulombEnergy_folded` at radius `A^{1/3}` | absolute charge coupling |
| `NuclearCharge` | `qH3/qHe3/qHe4`; `chargeEnergy3_H3 = 3/4`, `chargeEnergy3_He3 = 11/4`, `chargeEnergy4_He4 = 16/5`; `mirror_charge_difference = 2` | absolute coupling scale |
| `NuclearLine` | `lineCounts` gives H-3 `(0,2,1)`, He-3 `(1,2,0)`, He-4 `(1,4,1)`, C-12 `(3,12,3)`, O-16 `(4,16,4)`; `lineBinding_*` decompositions | Coulomb valley, boundary term |
| `AlphaPersistence` | `survivingPhases` count `Δ−gap`; `blockedPhases` count `gap`; `blocked_surviving_card_sum`; `isospinBudget_add_gap`; `alphaCountPhase_eq`; alpha nonneg/zero/capacity bounds |
| `NuclearDeformation` | `e8DeformationLedger`; quadrupole `σ=5`, pairing `χ=2`; `deformationWeight = shellWeight/(Δ+σ)=43/288`; `deformationExcess = max(P−82,0)`; `deformationBinding`; Z-dependent `deformationZFactor=(Z−82)/(ν−χ)` and `deformationBindingZ`; `nuclearMassPackingDeformed(Z)` candidates; two-shape `mixingMass`/`nuclearMassPackingCoexist` with mixing `V = shellWeight`; `deformationPairingFactor` and `nuclearMassPackingDeformedZPair` |
| `TwoLedger` | `nuclearMass`/`nuclearMassCapped`/`nuclearMassPacking`; `nuclearMassPackingTyped` with `s = σ/ν = 5/16`; `nuclearMassPackingClosure` with `w_c = σ/ν`; `nuclearMassPackingAlpha` with `Δ/D` per **whole** alpha closure `⌊min(Z,N)/2⌋`, linearly suppressed by the isospin gap over `Δ`; `nuclearMassPackingShell` with `Z=2(Δ−χ)`, `N=(σ−χ)(Δ−1)` and `Δ/(D+χ)` per excess neutron; `nuclearMassPackingShellPaired` reduces the odd-A shell cost by `(D−1)/D = 3/4`; `alphaCount_eq_budget` proves it is capacity × surviving `Δ`-budget; `mirror_h3_he3_typed` gives `free − 2s − Q_m` | `mirror_h3_he3` is a model identity, not the observed H-3/He-3 mass difference |
| `TwoLedger` | two-ledger mass `nuclearMass`; link asymmetry `±c/2` cancels the charge term; `mirror_h3_he3` proves the mirror is exactly the free `n−p−e` gap |
| `LatticeCharge3Energy` | single-charge energy, `greenCube3_nonneg`, `latticeChargeEnergy3_nonneg`, total response `743/51`, uniform-charge law `q²·743/51` |
| `LatticeCharge3` | `3×3×3` charge energies on `E8Action.CubeGreen3`'s exact Green function (moved there, Nov 2026); nearest `2591/5712`, face `46/119`, body `19/51`; calibrated nearest equals sphere; face and body are below sphere; `cube3Lap_green` certifies the 27-site Laplacian identity |
| `LatticeCharge` | `twoProtonEnergy` on the `2×2×2` cube; nearest pair `46/105`; `twoProtonEnergy_le_nearest`; `latticeChargeEnergy`, `latticeChargeEnergy_single`, `latticeChargeEnergy_zero`; `latticeChargeDifference_neg`; `latticeNormalization`/`normalizedTwoProtonEnergy`; `normalized_nearest_eq_sphere`; `latticeChargeDifferential` (zero at nearest, negative at body diagonal) |
| `LatticeGreen` | `pathGreen N i j = min(i,j)(N+1−max)/(N+1)`; `pathGreen_diag` self-energy; `pathGreen_symm`; exact agreement with `green3`/`green4` | 3D folded lattice |
| `NuclearPacking3D` | `cubeEdges n = 3n²(n−1)` via `cubeEdges_eq_card`; `cubeEdges_per_vertex` (`E/A=3−3/n`), monotonicity and `3/2 ≤ E/A ≤ 3`; typed partition `cubeEdges_channel_partition`, cardinality `cubeEdges_channel_card_sum`; `mixedPP/PN/NN`, `mixedChannelCounts_sum`; `packingClosureRank`, `packingClosureRank_cube`; the smallest volume-persistent cube `3×3×3` (`HadronSubstrate.MinimalCube.cube_interior_iff`) | 3D cubic packing + channel + closure counts |
| `NuclearTopology` | `closed_min_edges` (handshake: min degree 2 ⇒ `A ≤ edges`), `triangle_degree`, `triangle_edges`, `triangle_is_minimal_closed`; `tree_edges`; `cycleRank`, `triangle_cycleRank = 1`, `tetrahedron_cycleRank = 3`, `tree_cycleRank = 0` |
| `AxisSplit` | `axisB` split: reference axis unique (`reference_axis_card = 1`), three colour axes (`colour_axis_card = 3`), `axis_split`, `three_plus_one_axes` |
| `LinkWeights` | `coveringWeight_eq_covering` ties the common weight to the nucleon's covering, with its sign reversed. `boundaryWeight_eq_boundary` ties the splitting to the neutron boundary. `ppWeight`, `pnWeight`, `nnWeight` reuse these terms. `base_eq` and `neutron_boundary` recover the mass formulas. The weight sits in N2 (Encoding), as the covering does in the nucleon. |
| `E8AtomValues` | atom-ladder closure identities: `Δ+σ=(σ−χ)ν`, `2(Δ−χ)=82`, `(σ−χ)(Δ−1)=126`, `2(Δ+σ)=96`, `D(Δ+σ−χ)=184`, `(σ−χ)Δ+(ν+σ+χ)=152`, `(D+χ)(σ−χ)ν=288` |
| `Invariants` | `Δ,ν,σ,χ,D`; `colour_axes`, `reference_axes`, `three_plus_one`, `homo_pair`, `radius_exponent`, `sphere_factor`, `charge_coupling` |
| `NuclearCoordination` | 4 channels = 3 `pn` + 1 homo; `pnCapacity z = (σ−χ)z`, `homoCapacity z = z/χ`; `one_proton_max_neutrons = 3`, `two_proton_max_neutrons = 6`, H-3/He-3/He-4 within capacity |
| `NuclearBinding` | `pairwise_binding` gives the four-body sum and mirror difference for arbitrary mirror inputs. The numeric tests live in e8p. | Common pair weights |
| `NuclearPacking` | `cliqueEdges`; face sharing `(3/3/9)`, vertex sharing `(7 vertices, 12 edges)`, edge sharing `(6 vertices, 11 edges)`; `packing_laws`; `shared_closure_once` | packing geometry |
| `NuclearSelection` | `GraphCandidate`, `exists_least_graph_cost`, `selectedGraph_min`, `GraphPersists`; `graphs4` enumerates degree-≤4 graphs on 4 vertices, `tetrahedron_mem_graphs4` | cost weights |
| `LinkModes` | `linkSpectrum = [4,1,1]`, row sum 4; `effectiveLinks A light = A + light/2`; `residual_eq_light` identifies the residual with half the light-mode weight | colour/generation light-mode occupation |
| `SystemTower` | `Level` (particle/nucleon/nucleus/atom), `LevelBudget` (toll/margin/sharedLinks, positive cost magnitudes subtracted), `latticeSum`, `boundMass`; `boundFootprint` sums the constituent, nucleus and atom accounts via `OccupancyCost.cost_tower`. `gap_eq_level_budgets` identifies the periodic-table gap with the nucleus+atom budget | the numeric per-level budgets |
| `NuclearMass` | `latticeMass n = Z m_p + N m_n`; `PersistsMass` = no decay lowers it; beta lowers it (`latticeMass_betaMinus_lt`), so `N>0` fails mass-persistence (`not_persistsMass_of_neutron`); α and fission conserve lattice mass (`alpha_mass_eq`, `fission_mass_eq`) | full persistence needs the channel rate/selection |
| `ElectronCloud` | `SpinOrbital`, `Cloud = Finset SpinOrbital` (Pauli), `orbitalEnergyEV = −R∞/n²`, `fillCloud` (lowest-n), `AtomSystem.massME` = nucleons + electrons + cloud binding/c² | screening/exchange, electron correlations |
| `FissionYield` | `fissionSplitWith`, `FissionYield`, `fissionYields` (Sn-132 + neighbouring Sn + symmetric), `FissionSplit.lightShellDistance`, `fissionYieldWeight = exp(−(shellWeight/Δ)·d_light)`, `fissionYieldRate`, `fissionYieldLifetime`, `fissionYieldMeasureScale = Δ²/(D+σ) = 1849/9`, `fissionSubshellN1=142`, `fissionSubshellN2=148`, `fissionSubshellCost`, `fissionFullSum`, `fissionFullRate`, `fissionFullLifetime`, `fissionTestNuclei` | E8 fragment-yield weights |
| `FissionSurface` | `FissionSplit`, `symmetricSplit`, `sn132Split`, `fissionSplits`, fragment `shellGain`, `shellCost`, `coulombCost`, `cost`, `fissionSurfaceRate`, `fissionSurfaceLifetime`; finite two-channel surface; `fissionSuperheavyThreshold = 2Δ+2σ+2χ = 100`, `fissionSuperheavyCost = χ·max(Z−100,0)`, `FissionSplit.costWithGovernor` | numerical barrier surface / yields |
| `FissionFissility` | `fissionFissilitySlope = σχ = 10`, `fissionFissilityThreshold = Δ−D = 39`, `fissionCostScale = 1849/27`, `fissionFragmentShellWeight = 43/6`, `fissionFissilityCost = fissionCostScale − fissionFissilitySlope(Z²/A−fissionFissilityThreshold)`, `fissionShellCorrection` (N>152 subtracts 43/6), `fissionCostE8`, `fissionRateE8`, `fissionLifetimeE8` | first-principles barrier distribution |
| `FissionFinite` | `fissionCostScale = Δ²/(ν+D+σ+χ) = 1849/27`, `fissionRateScale`, `fissionLifetimeScale` | fissility/Q-dependent barrier set |
| `FissionAsymmetry` | `sn132` (`Z=magic50`, `N=magic82`), `fissionComplement`, `asymmetricFissionChannel`; `sn132_double_magic` | fragment yields and mass split |
| `AlphaConfiguration` | E8 Nilsson parameters `κ=1/ν`, `μ=χ/σ`, `δ=1/σ`; `alphaNilssonGap`, `alphaMixingHindrance = σ/(gap+1/χ) = σχ/(χ·gap+1)`, `alphaMixingHindrance_eq`, `alphaTwoLevel`, `alphaMixingResolvent`, `alphaMixingHindrance_eq_resolvent`; `alphaMixingV = κμδ = 1/200`, `alphaMixedGap`, `alphaMixingHindranceFull`, `alphaMixingHindranceFull_zero`, `alphaCostConfiguredFull`, `alphaLifetimeConfiguredFull`; `alphaCostConfigured`, `alphaLifetimeConfigured`; odd-A only | first-principles mixing amplitudes |
| `AlphaHindrance` | `AlphaLevel`, `AlphaLevel.ofOrbital`, `AlphaLevel.degeneracy`, `spinMismatch`, `parityChange`, `spinDegeneracy`, `alphaCostSpin`; `alphaBlockedNucleons`, `alphaOpenCapacity`, `alphaBlockingHindrance`, `alphaCostBlocked`; `u235Level`, `th231Level`, `pu239Level`, `u235DaughterLevel`, `u235Nuclide`, `pu239Nuclide`, `u235_hindrance_units`, `pu239_hindrance_units`; `u235ParentOrbital`, `th231DaughterOrbital`, `pu239ParentOrbital`, `u235DaughterOrbital`, orbital-level identities; `alphaHindrance`, `alphaCostHindered`, `alphaLifetimeHindered` with supplied hindrance scale | E8 level-ladder derivation of the scale |
| `AlphaFinite` | `alphaFiniteRate = attempt · alphaWidthE8`, `alphaFiniteLifetime`, `alphaWidthE8_eq_phase_barrier`, `alphaFiniteLifetime_ratio`; `alphaWorkload = alphaCapacity`, `alphaFlux = 1/Δ`, `alphaAttempt = cKf`, `alphaFiniteRateE8`, `alphaFiniteLifetimeE8`, positivity; `alphaCostScale = Δ²/(ν+σ)`, `alphaActivation`, `alphaRateScale`, `alphaLifetimeScale`; `alphaCostQ`, `alphaActivationQ`, `alphaRateQ`, `alphaLifetimeQ`; `alphaCostQ2 = (Δ/(D+2χ))Z/√Q − (2Δ−χ)`, `alphaActivationQ2`, `alphaRateQ2`, `alphaLifetimeQ2`; representative `u238`/`cm244`/`cf252` | absolute attempt frequency |
| `CollectiveE8` | `fissionBarrier_eq=43/6`; `fissionChannelE8`; `alphaBarrierGeiger`, `alphaQ`; `magicDistance`, `daughterShellGapZ/N`, `daughterShellDistance` (Euclidean; U-238 10, Cm-244 √40, Cf-252 0), `alphaPreformationShell`, `alphaBarrierShellPreformed`; `daughterClosureHindrance`, `alphaPhaseSpace`, `alphaWidthE8`, `alphaMeanLifeE8`, `alphaRelativeLifetimeE8` | frontier-local alpha model; rates/lifetimes |
| `CollectiveRate` | `barrierRate`, `collectiveRate_pos`, `collectiveMeanLife_pos`, `PersistsOn`, `persistsOn_mono`, `persistsOn_nil`, `not_persistsOn_of_lt_meanLife`; `tollTime`, `PersistsAtToll`, `persistsAtToll_iff` |
| `FragmentOverlap` | the α/fission fragment overlap (the hadron `Emission` analogue): `fragmentOverlap`, `fragmentWidth = barrierRate · overlap² · phase`, `fragmentWidth_eq_partialWidth` (= `T²·phase` with `T = √barrierRate · overlap`), positivity | the fragment configuration (the overlap value) |
| `NuclearRateUnit` | the Governor attempt frequency candidate: `attemptFrequency = χ/Δ = 2/43` (`attemptFrequency_eq`), `governorChannelRate_eq` (= `RateModel.channelRate` with `β·c0 = χ/Δ`). Compared with the α table (this file, §Comparison): the capacity attempt `min(Z,N)/(2Δ)` used by `AlphaFinite` is closer | the identification `β·c0 = χ/Δ` |
| `NuclearOccupancy` | the nucleus occupancy `A = Z + N`, the closure predicates (`ProtonClosed`/`NeutronClosed`/`DoublyClosed`), the frontier closure pair (`frontier_doublyClosed`: `Z=96`, `N=152`; `frontier_occupancy = 248`) | the saturation / deformation cost functional |
| `PersistenceSelection` | the exit table wired into the rate layer: `nuclearExitRateSystem`, `nuclearExitRateSystem_totalRate`, `nuclearPersistsOn_iff`, `PersistenceRate.selectedSystem_min` | the barrier/rate unit (`NuclearRateUnit`) |
| `CollectiveRegime` | collective envelope; `alphaChannel`, `fissionChannel`, `alphaChannel_totalMass`, `fissionChannel_totalMass` |
| `CollectiveRegime` | collective/fission channel envelope; `collectiveMass`, `CollectivePersists`, `collectiveMass_eq_parent_of_forall` |
| `FermiFunction` | `coulombEta = ZαE/p`, `fermiFunction = 2πη/(1−e^{−2πη})`; `fermiFunction_pos`, `fermiFunction_ge_one`; `fermiMomentumFactor = F·p` extended at `p=0`, `fermiMomentumFactor_pos`, `one_sub_exp_neg_ge`, `fermiMomentumFactor_le` (bound `p + 2πZαE`) | exact three-body measure and integrability |
| `DecayInstantiation` | `betaDecayChannel`, `alphaDecayChannel`, `fissionDecayChannel`, `fissionYieldDecayChannel` (one six-pillar channel each, slots per `PersistenceMechanics.Decay.DecayChannel`); each `*_rate_eq` recovers the existing rate. |
| `PersistenceComplex` | the packing as one complex: `packingFaces`, `packingCells` (`3n(n−1)²`, `(n−1)³` at `A = n³`); `packing_euler` (`V − E + F − C = 1`); `packingClosureRank_eq_faces_sub_cells` (cycle rank = faces − cubes); `phaseMargin_eq_one_add_governor` (`41/43 = 1 + governorTerm`); `alphaPhaseFraction_eq_governor` (`1 − gap/Δ`); `NeutronPrediction.neutronMarginFactor_eq_substrate`; `neutronMargin_survivingPhases`, `neutronMarginFactor_eq_phaseFraction` (the neutron margin is the alpha phase fraction at gap `χ`) | |
| `NuclearDecay` | `betaQ`, `nuclearBetaPlusQ`, `nuclearAlphaQ`, `nuclearFissionQ`; `NuclearMassAllowed`, `betaMinusMassAllowed`, `betaPlusMassAllowed`, `alphaMassAllowed`, `fissionMassAllowed`; Q-equals-channel-mass identities; `nuclearDecayRegime`, `pb/u/cm/cf_nuclearDecayRegime`; `e8NuclearCost`, `persists_e8NuclearCost_of_no_lower`, `not_persists_e8NuclearCost_of_lower`; `NuclearLedgerKind`, `nuclearLedgerKind`, `regimePersists`, `smooth_regimePersists_iff`, `collective_regimePersists_iff`, `cm/cf` selection; `NuclearExit`, `nuclearExits` (β±, α, fission table), `NuclearExit.toChannel`, `nuclearExitChannels`; `pb/u/cm/cf_exitTable_regimePersists_iff`, `cm/cf_alpha_regimePersists_iff` | channel rates/lifetimes |
| `SpectralWaveBridge` | `spectralFraction`, `spectralDecayChannel`, `spectralDecayChannel_rate/lifetime`, `betaSpectralRate_eq_effectiveWidth`, `spectralAmplitude`, `betaSpectralWeight_eq_normSq_amplitude`, `betaSpectralRate_eq_amplitude_probability`, `SpectralDecoherenceChannel`, `spectralMeanCost`, `spectralDecoherenceChannel`, `spectralDecoherenceRate` | structural bridge to `EffectiveAction`/`DecayChannel`; phase cost is a model input |
| `SpectralDecoherenceInstances` | `muon/neutron/pion/kaon/neutralPionDecoherenceChannel`, corresponding `*_rate` theorems | same finite spectra; phase cost kept separate from population lifetime |
| `CollectiveWaveBridge` | `collectiveFraction`, `collectiveDecayChannel`, `collectiveDecayChannel_rate/lifetime`, `collectiveFiniteRate_eq_effectiveWidth`, `collectiveAmplitude`, `collectiveBarrierWeight_eq_normSq_amplitude`, `collectiveFiniteRate_eq_amplitude_probability`, `collectiveMeanBarrier`, `collectiveDecoherenceChannel` | alpha/fission barrier weights as wave probabilities; phase cost model input |
| `NuclearExitWaveBridge` | `nuclearExitBarrier`, `nuclearExitFraction`, `nuclearExitDecayChannel`, `nuclearExitDecoherenceChannel`, rate/lifetime theorems | standard β⁻/β⁺/α/fission exit table in the wave/decay form |
| `CollectiveFinite` | finite collective barriers; `collectiveBarrierWeight`, `collectiveFiniteRate`, positivity | barrier set selection |
| `ClockHierarchy` | `periodUpdates = Δ` root updates per period; `nestedPeriod` (in root updates), `nestedFlux`, `parallelRate`, `serialLifetime`, `clockDividedRate`, positivity and product identities; `nestedPeriod_10_2_6 = 5160` | composition law is a model question |
| `AlphaClockComparison` | `capacityPeriod`, `gatedPeriod`, `alphaAttempt_eq_inv_capacityPeriod`, `alphaNestedAttempt`, `capacity_vs_nested_ratio = workload²` | current capacity convention contrasted with nested clocks |
| `SpectralMeasure` | `betaChannelMeasure`, `betaSelectedProbability`, `betaSelectedProbability_nonneg`, `neutronSelectedProbability`, `muonSelectedProbability`; finite spectral weights as a `ChannelMeasure` | numerical normalization |
| `BetaDecay` | `betaDaughter`, `betaQ`, `betaAllowed`, `betaChannel`; `betaWidth = (G Vud)²M²f/(2π³)`, `betaWidth_pos`, `betaLifetime`; `betaEndpoint`, `betaPhaseSpace`, `betaWidthRecoil`, `betaLifetimeRecoil` with supplied Fermi function and radiative factor | supplied nuclear matrix element and Fermi/radiative factors |
| `NuclearLedger` | `certifiedMass = nuclearMassPackingShellPaired` on `certifiedDomain = deformedFrontier`; `certifiedDomain_cm`, `certifiedDomain_cf`, `certifiedMass_decomp` |
| `CertifiedNumerics` | `cbrt` (binary-search integer cube root, `cbrt_spec`); computable `ℚ` bounds `rpow23Lo`/`rpow23Hi`/`sqrtLo`/`sqrtHi` with `rpow23_bounds_auto`/`sqrt_add_one_bounds_auto`; interval API `mul_bounds`, `inv_bounds` | interval analysis (treated as analysis, not selection) |
| `CertifiedEnclosure` | `packingBindingTyped_eq`, `chargeTermSphere_eq`, `certifiedMass_eq`, `packingWeight_bounds`; `alphaCountQ`/`shellCorrQ`; computable `cmLo`/`cmHi`; **general** `certifiedMass_bounds` (`cmLo Z N d ≤ certifiedMass Z N ≤ cmHi Z N d`, any nucleus); regression `certifiedMass_c12` (`21875 < certifiedMass 6 6 < 21877 m_e`) | interval analysis (treated as analysis, not selection) |
| `NuclearRegime` | regime classification through the `Z=96`, `N=152` deformed frontier; `cm_at_frontier`, `cf_beyond_frontier` |
| `SingleParticle` | schematic `nlj` orbital sequence through `126` and `184`; `nuclearOrbitals126_occupation`, `nuclearOrbitals184_occupation`; schematic `orbitalEnergy`, `orbitalLevels`, `cumulativeEnergy`, `smoothEnergy`, `strutinskyCorrection`; `spinOrbit`, `nilssonEnergy`, `nilssonLevels`, `nilssonCumulative`, `nilssonCorrection` |
| `ShellSystem` | shell pillars: Capacity `2j+1` and the oscillator `2n+l` order (`orbital_capacity`, `oscillator_order`), the cumulative ladder carries the magic numbers (`closures_on_ladder`); Map `χ` is the closure boundary (`mapTerm_eq`); Protocol is the orbital successor (`protocol_deterministic`); Toll is emission (`shellEmissionWidth_eq_partialWidth`); Margin is the reference cone (`marginSpace_card = 343914`); `l2_ratio_forced` and `e8OrbitalOrder` for the recorded fine order with `κ = χ/Δ`; spacing `ℏω(A) = χ·m_p/(Δ·A^{1/3})` (`shellQuantum`, `shellQuantum_cube`, `shellQuantum_antitone`) — about 6% above `41 A^{-1/3}` MeV | the uniform-coupling reading of spin–orbit |
| `ShellGaps` | closures as gaps: with `κ = χ/Δ` the largest gaps are `20, 40, 70` (`shellSystem_gaps`, `shellSystem_oscillator_closures_dominate`); with `κ = 1/ν`, `μ = χ/σ` in the standard Nilsson form they are `2, 8, 20, 28, 50, 82, 126` (`nilssonE8_gaps`, `nilssonE8_spinOrbit_closures`); smooth reference is the plain oscillator (`ho_degeneracy`, `l2_shell_average`, `spinOrbit_trace_zero`); `1/ν` is one over the channel count and one sector's symmetries reach all `16` channels (`nilssonKappa_eq_channel`, `sector_orbit`); `μ = χ/σ` is the quark latency ratio (`nilssonMu_eq_latency`); α level formulas compared (`nilssonEnergy_inverts_shells`, `alpha_standard_gaps`) | the reading of spin–orbit as a uniform coupling over the sector's channels |
| `ShellMass` | `certifiedMassFull = certifiedMass + ℏω·(Strutinsky)` dependency edge with a rational enclosure; comparison only (the E8 shell term is 3–4× the ledger residual and uncorrelated, §Comparison) | not a published mass |
| `IsospinLedger` | closed form of the typed link binding `L(A)·(w + s(N−Z)/A)` (`packingBindingTyped_closed`), constant per-step change `2sL(A)/A` (`packingBindingTyped_step`): the link ledger is linear in `N−Z`; like `1` and unlike `4` are `PersistenceMechanics.PairStates` at `k = 2` (`likePersistingStates_eq_antisymmetric`) | comparison with the stability valley (§Comparison) |
| `HundRule` | Hund's first rule from the persistence filter: same-spin pairs `C(up,2)+C(down,2)` are maximized by the aligned split (`hund_maximizes`), uniquely up to mirror (`hund_unique`), `2S = min(k, 2m−k)` (`hundSpin2_eq`). `groundMultiplicity_aufbau` gives the predictions. The observed table and exceptions live in e8p. | the fill order (`Aufbau`) |
| `NuclearShells` | `e8ShellLadder`, `e8ShellOccupations` aliases; `nuclearMagic = [2,8,20,28,50,82,96,126,152,184]`, each closure proved as an E8 expression; `nuclearShellSizes = [2,6,12,8,22,32,14,30,26,32]` |
| `Shells` | `orbitalCapacity l = 2(2l+1)`, `shellCapacity n = 2n²`, `shell_capacities : 2,8,18,32` | spin-1/2, angular-momentum degeneracy |
| `HeldHydrogen` | `spectrum`, `ground_unique`, `levels` | continuum point pull, no orbital angular momentum |
| `Hydrogen` | `rydbergEV_bounds : 13.6056930–13.6056931 eV`; `bohrRadius_bounds : 0.5291772–0.5291773 Å`; `hydrogenLevel_ratio`; `ground_is_lowest` | electron rest energy and `ħc` as unit inputs; certified `α` |
| `NucleusInterface` | the nucleus as a `CompositeExecution` of `A` nucleon records: catalogue charge labels (`nucleon_charges`, `nucleonLabel`), total `Z` (`nuclide_charge`), read exactly (`nucleus_reads_charge`); a charged nucleus carries flux on every shell (`charged_nucleus_shells_carry`); a matched boundary admits any flux (`matched_admissible`); `nucleus_persists` | overhead, capacity, binding and whole are inputs |
| `AtomInterface` | the atom as a `CompositeExecution` of the nucleus record and `Z` electron records: labels relative to the nucleus (`atomLabel`, `atom_labels`), neutral (`atom_neutral`), no flux out (`atom_admissible`); `atom_persists` | overhead, capacity, binding and whole are inputs |
| `HydrogenInterface` | hydrogen as `AtomInterface.atom` at `Z = 1` (proton record + electron record): charges `-1`, `+1`, total `0` (`hydrogen_neutral`), fixed by the proton reference (`hydrogen_labels`, `reads_absolute`); neutral, so Gauss forces no flux out (`neutral_shells_free`; a lone part forces flux in every shell, `lone_part_shells_carry`), transfer admissible (`AtomInterface.atom_admissible`); the binding fits in one line (`binding_in_one_line`; the nucleon's needs more than ten); `hydrogen_persists` | reading: overhead = the ground binding's phase; binding Protocol and whole are inputs |
| `Hyperfine` | the spin-spin contact flip `(8π/3) α (g₁/2m₁)(g₂/2m₂) \|ψ(0)\|²` with the Bohr density (`contactFlip`, `bohrDensity`): `positronium_magnetic` `α⁴m/3`, `positronium_flip` `7α⁴m/12` (with the triplet's annihilation), `hydrogen_flip` `(8/3)α⁴μ(m₁/m₂)m₁(m_red/m₁)³`; leading order against data: positronium `+0.49%`, hydrogen `−0.11%` (measured `μ_p`), muonium `−0.21%` (`tools/hyperfine_contact.py`); an atom's binding fits in one line, so a flip is a contact share of a line, not whole lines (E8Action `PairSubRecord`) | the continuum magnetic-dipole contact and the annihilation term are readings, as `Hydrogen`'s Bohr levels are |
| `ProtocolCandidates` | finite set cohorts (`candidateCohorts`), weak-partner filter (`candidateCohortsWeak`), least-cost selection | set version (multiplicity lost) |
| `ListCohorts` | multiplicity-preserving list cohorts; `charge3`/`listCharge3`, odd fermion parity, weak partner; `muon_list_mem`, `electron_list_not`, `electron_neutrino_list_not` | nuclear candidate set and E8 rates |
| `TransitionSelection` | `TransitionFamily`, `familyCost`; every nonempty candidate set has a least-cost family (`exists_least_cost`); `selectedFamily_min` and `selectedRate_le`; `selected_is_persistence_optimum` | the candidate set of substrate families |
| `PersistenceRate` | `RateSystem`, `totalRate`, `Persists` = total hazard zero, `not_persists_of_pos`, `Rates.meanLife` for positive total rate; least-hazard selection (`exists_least_totalRate`, `selectedSystem_min`) | E8 channel rates |

## Model identifications

These are E8 ratios. The physical assignment is a model input. Most weights have the form `Δ/k` or `Δ²/k`.

| Weight | `k` | Reading |
| --- | --- | --- |
| alpha closure `Δ/D` | 4 | the 4 links or 4 nucleons of a square |
| shell `Δ/(D+χ)`, fission fragment shell | 6 | the 6 links of a bulk vertex |
| fission yield `Δ²/(D+σ)` | 9 | the 9 nucleons of a `3×3` face |
| fission cost `Δ²/(ν+D+σ+χ)` | 27 | the 27 nucleons of the smallest `3×3×3` cube |
| alpha cost `Δ²/(ν+σ)` | 21 | none |
| deformation `Δ/((D+χ)(σ−χ)ν)` | 288 | none |

Two counting rules were scored in advance. Counting the links that an event closes matches 2 of 6. Counting the nucleons that take part matches 3 of 6. So no single participant rule derives the weights.

## Candidate and experimental modules

These modules are exploratory. They are not part of `certifiedMass`. Each module docstring starts with the same status line.

| Module | Status | Limit |
| --- | --- | --- |
| `NuclearDeformation` | candidate | The training fit is good. The holdout fails at `±0.01 u`. |
| `SingleParticle` | structural | The Nilsson/Strutinsky terms are not predictive yet. |
| `CollectiveRegime` | structural | It gives a mass envelope only. |
| `CollectiveRate` | structural | The barrier normalization is open. |
| `AlphaClockComparison` | candidate | The clock convention (capacity or nested) is not chosen. |
| `ShellGaps` | candidate reading | The closure ladder is checked. The uniform spin-orbit coupling is a candidate reading. |

## E8 provenance audit

| item | status |
| --- | --- |
| spin factor `2` | **derived** from PM-2 `PL.trace = 2` (`Shells.spinStates_eq_trace`); `Nucleon.spinStates` reuses it |
| orbital degeneracy `2l+1` | supplied angular-momentum representation, not derived from E8 |
| `m_e`, `ħc` | supplied unit inputs |
| isotope masses, standard mass numbers, Aufbau order | frozen comparison/display data |
| muon/tau/pion/kaon/quark mass formulas | E8 formulas, but not the six-pillar ledger |
| link-mode occupation | open derivation |

## Mass-formula pillar audit

See [`HadronConstants/OVERVIEW.md`](../HadronConstants/OVERVIEW.md). The proton and neutron are the only
masses that use the full six-pillar ledger, and they are the template the nucleus ledger reuses
(`LinkWeights`).

## What is derived vs input

- Derived: nucleon charge/baryon from substrate channels; shell combinatorics;
  hydrogen readouts from `α`; nuclear conservation and selection structure;
  proton stability; allowed tree-level particle decays.
- Input: spin-1/2, one protocol per colour axis, the `ħc`/`m_e` unit conversions,
  and — crucially — the **nuclear binding/cost order and channel rates**.
- Compared, not matched: the stability valley above `A ≈ 56` (`IsospinLedger`; the ledger has no
  `(N−Z)²` restoring term), shell closures with `κ = χ/Δ` (`ShellGaps`).
- Not yet derived: nuclear lifetimes and numeric particle lifetimes (deferred).
- Readings (stated with their comparison, not theorems):
  - spin–orbit as a uniform coupling over the coordinate sector's `ν = 16` channels, strength
    `1/ν` (`ShellGaps.sector_orbit` proves the transitivity; the closures `2, 8, 20, 28, 50, 82,
    126` and O-17 `d` splitting `5.29` vs `5.08` MeV compare; N-15 `p` `3.32` vs `6.32`);
  - the `l²` ratio `μ = χ/σ`, the same ratio as the quark latency leak (`nilssonMu_eq_latency`);
    empirical Nilsson `μ` grows from `≈ 0` (`N ≤ 2`) to `≈ 0.6` (`N = 5`), E8 has one constant;
  - the shell spacing `ℏω(A) = χ·m_p/(Δ·A^{1/3})` has no `A^{-2/3}` term: 6% above
    `41 A^{-1/3}` MeV at all `A`, 24% above the two-term fit `45 A^{-1/3} − 25 A^{-2/3}` at `A = 16`.

## Comparison

Comparison data only. The current values are in `tools/e8p/e8p_output.txt`. Read a residual together with its regime: the smooth ledger, or the collective/fission regime.

### Nuclear mass residuals

`certifiedMass` matches the measured stable-line masses to rms `5.0 m_e` (mean `−6.4`). The sample is the 26 frozen nuclei with `12 ≤ A ≤ 208`. The residual is `certifiedMass − m_iso` in atomic mass units.

| nucleus | residual (u) | regime |
| --- | --- | --- |
| He-4 | −0.00014 | light |
| C-12 | +0.00076 | light |
| O-16 | −0.00018 | light |
| Ca-40 | −0.00674 | light |
| Ni-62 | +0.00029 | mid |
| Sn-120 | −0.00606 | mid |
| Pb-208 | −0.00363 | mid |
| U-238 | +0.00246 | deformed |
| Cm-244 | +0.02406 | frontier |
| Cf-252 | +0.02234 | beyond frontier |

Every tabulated nucleus has even `min(Z,N)`. The whole-closure count `⌊min(Z,N)/2⌋` leaves these values unchanged.

The link binding is linear in `N−Z` (`IsospinLedger.packingBindingTyped_closed`). So the ledger has no `(N−Z)²` valley above `A ≈ 56`. A SEMF regression, an occupancy term, a link-count replacement and a persistence-weight term were tested. None lifts the floor. The E8 shell term has rms `14–20 m_e` and correlation `0.03` or `0.37` with the residual. It does not improve the ledger. Cm/Cf are a regime change, not an outlier. See the `IsospinLedger`, `ShellMass` and `NuclearOccupancy` docstrings.

### Mirror nuclei (charge term)

Comparison only. The data are the AME2020 atomic masses (`mass_1.mas20.txt`, AMDC/IAEA;
Chinese Physics C 45, 030002 (2021), DOI `10.1088/1674-1137/abddaf`). The sample is the 63 mirror
pairs with `|N−Z| = 1` or `2` and `5 ≤ A ≤ 75`, with both masses measured. The packing, closure,
alpha and shell terms cancel for a mirror pair. So the mass difference isolates the charge term,
the typed `σ/ν` channel asymmetry and the free-nucleon swap.

Let `d = Z−N`. The E8 split is `swap = d(p+1−n)`, `typed = d·2e·(5/16)/A` and
`charge = d·(πD/(2σ))(3/5)(A−1)/√(A^{2/3}+1)`, with `e = 3(A−A^{2/3})`. The measured charge
coefficient is `k ≈ 1.30 m_e`. This is `1.733 ± 0.05` times the present `c·3/5 = 0.754`, and it
is flat in `A`. The `|N−Z| = 1` and `2` sets agree (1.733 and 1.720). The measured coefficient is
within 3.5% of `c = πD/(2σ) = 1.257`, that is, of the charge term without the single `3/5` sphere
factor.

The mirror data do not support the typed `σ/ν` term. A two-parameter fit gives it a negative
coefficient. The apparent rise of `(meas−swap)/(E8−swap)` with `A` is the dilution of the E8
typed term, not a radius-law effect: the charge-only ratio is flat.

Dropping the `3/5` alone adds `+245 m_e` to Sn-120. So the bulk weights have been compensating.
The absolute masses do not separate the charge term from the bulk. `LatticeCharge3` has the exact
lattice Green function, but `latticeNormalization3` calibrates it to `sphereCoulomb` and so
imports the `3/5`. The uncalibrated lattice coefficient is open.

### Alpha lifetimes

The frontier-local width uses `B = (43/14)·Z/√Q + (σ/2)·d` and `F = exp(−ν/(d+1))`, with `τ ∝ exp(B)/F`. With the improved cost `C = (43/8)·Z/√Q − 84`, most of the 11 emitters are within a factor of four. U-235 is the outlier. The two-level mixing `σχ/(χ·gap + 1)` fixes U-235 (`0.99`) and Pu-239 (`1.01`). It leaves the even-even chain unchanged. The absolute `cKf` scale is too long by about `10¹⁵`. The width is frontier-local, not a universal Geiger–Nuttall law.

### Fission

The E8 cost is `C = 1849/27 − 10·(Z²/A − 39)`, with the `N=152` shell gain `43/6`. The five-nucleus set (U-238, Cf-252, Fm-254, No-252, Rf-256) is within a factor of about `2.4`. The full-yield sum with scale `Δ²/(D+σ) = 1849/9` puts all five within a factor of about `1.6`. The superheavy governor `χ·max(Z−100, 0)` gives a factor of about `4`. The out-of-sample U-234 and Pu-242 failures sit at `N=142` and `N=148`. The subshell costs `+Δ/σ` and `−Δ/ν` fix them (`FissionYield.fissionSubshellCost`). The one-shot scale is a candidate, not a universal law.

### Beta and neutron

The finite `n×n×n` Dirichlet cube gives the mode weight `w = exp(−λ)`, with `λ = 6 − 2cos(πa/(n+1)) − 2cos(πb/(n+1)) − 2cos(πc/(n+1))`. The open-weight fraction is smooth and cutoff-controlled (`tools/spectral_beta.py`).

| n | E=2 | E=4 | E=6 | E=10 |
| --- | --- | --- | --- | --- |
| 3 | 0.452840 | 0.783118 | 0.989261 | 0.999906 |
| 4 | 0.288109 | 0.815430 | 0.979104 | 0.999982 |
| 5 | 0.452504 | 0.853439 | 0.986638 | 0.999959 |
| 6 | 0.550541 | 0.866333 | 0.982722 | 0.999933 |
| 8 | 0.552289 | 0.878052 | 0.985674 | 0.999947 |
| 10 | 0.570565 | 0.882195 | 0.985418 | 0.999949 |

The fraction is not a lifetime. It multiplies the unknown `β·c0`. The old `3³` neutron template with the `41/43` margin (`877 s`) is retired. The current neutron is the HadronSubstrate continuum route (`923.37–923.39 s`, `HadronTransitions.NeutronContinuum`).

### Decay labels

`prediction`: an E8 value before comparison. `candidate`: an E8 form that data support. `calibrated`: uses a measured reference. `structural`: a channel or identity only. `blocked`: a missing E8 input.

## Six-pillar presence audit

The `DecayInstantiation`, `ShellSystem`, `System`, `SystemTower` modules do not yet instantiate
`PersistenceMechanics.PillarNecessity.Model` with their own dynamics. Named ledger terms,
rate factors and routing constraints do not establish the six lifetime
mechanisms. See [TODO](TODO.md#six-pillar-necessity-execution-bridges-still-open)
for the mechanism missing in each system. No numerical definition changes.
