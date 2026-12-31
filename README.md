This repository contains Lean proofs for the Physics application of Persistence Mechanics.

# Overview

Persistence Mechanics describes the basic mechanics for any complex system that persists. The paper on Persistence Mechanics can be found here: https://github.com/meta-r0ze/Persistence-Mechanics.

This repository is a sandbox for testing the completeness/limits of Persistence Mechanics in an environment where there is no outside influence (aka a vacuum structure), to see what structures emerge. PM describes the attributes of systems that can persist which we use to filter out candidates that can't or list the only thing that can. The goal is to not insert experimental Standard Model constant values, equations, or free parameters and instead satisfy only the structural and informational constraints of PM. This is done recursively in Lean, keeping a traceable dependency chain back to the PM axioms. We then compare the output to the Standard Model and experimental physics values.

The result preserves EFT's working structure while proposing values for constants and structural gaps from PM alone. It is an open, falsifiable hypothesis for a candidate information-theoretic dual to the Standard Model, not a replacement. PM's primary addition to obtain this result is starting from the requirement that the universe persists.

## Lean src/ overview

The Lean modules are as follows, each building on what comes before it. When something in or on the substrate matches something from Physics, the standard name is used for readability. Cascading Persistence Mechanics across these substrates produces formal analogues, limiting forms, and structural counterparts to familiar results in the Standard Model, effective field theory, and general relativity.

### Lean proofs for Persistence Mechanics
 * [Persistence Mechanics](src/PersistenceMechanics): survival/hazard, selection, etc. Everything rests on [distinguishability](src/PersistenceMechanics/Distinguishability.lean) across occurrences.
   * Action, conservation and time: [least cost wins](src/PersistenceMechanics/Selection.lean#L77), [why decay is exponential](src/PersistenceMechanics/HazardForm.lean#L109), [everything finite returns](src/PersistenceMechanics/Distinguishability.lean#L99), [no infinite rush](src/PersistenceMechanics/Pillars.lean#L154)
   * Six pillars: [all six are needed](src/PersistenceMechanics/PillarNecessity.lean#L190), [the six are enough](src/PersistenceMechanics/PillarSufficiency.lean#L107), [there is no seventh](src/PersistenceMechanics/PillarSufficiency.lean#L135)

We then solve like we do for other PM systems: the substrate, its action, constants, transitions and transfers.

### PM applied to the Vacuum to get E8

 * [E8 Substrate](src/E8Substrate): PM's Six pillars on the vacuum giving the E8 lattice with its [split on D4](src/E8Substrate/Channels.lean#L123) and [constrained attributes](src/E8Substrate/DerivedParameters.lean#L59) ([Δ = 43](src/E8Substrate/Clock.lean#L357), [ν = 16](src/E8Substrate/Channels.lean#L135), [σ = 5](src/E8Substrate/DerivedParameters.lean#L48), [χ = 2](src/E8Substrate/DerivedParameters.lean#L41), [D = 4](src/E8Substrate/Sectors.lean#L95), [one time dimension](src/E8Substrate/DerivedParameters.lean#L32)). Note: [E8 is unique](src/E8Substrate/E8Unique.lean#L446), and only E8 persists by itself ([proof](src/E8Substrate/Vacuum.lean#L166)). Rank 10 [isn't even an option](src/E8Substrate/VacuumIndependence.lean#L273), and rank 16 [gives two choices](src/E8Substrate/VacuumIndependence.lean#L264), E8×E8 and D16⁺, with nothing inside to pick one (sorry not sorry, heterotic string theory).
 * [E8 Action](src/E8Action): PM's OperatorAction on the substrate resulting in operational Lagrangian that is analogous to both the [Lagrangian](src/E8Action/LatticeSiteAction.lean#L273) ([Dirac](src/E8Action/Dirac.lean#L38), [Yang–Mills](src/E8Action/LatticeSiteAction.lean#L189), [Maxwell](src/E8Action/GaugeContinuum.lean#L98), [Higgs-like link](src/E8Constants/SectorLinks.lean#L39)) and [General Relativity](src/E8Action/LinearGravity.lean#L584) ([Schwarzschild](src/E8Action/CapacityMetric.lean#L404), [black hole horizon](src/E8Action/CapacityMetric.lean#L437), [cosmological constant](src/E8Action/CapacityMetric.lean#L370), [gravitational waves](src/E8Action/LinearGravity.lean#L821)).
   * Quantum: [Born rule](src/E8Action/ReadoutRule.lean#L149), [spin ½ sign flip](src/E8Action/CarrierStatistics.lean#L55), [Pauli exclusion](src/E8Action/CarrierStatistics.lean#L133), [entanglement](src/E8Action/Entanglement.lean#L138), [Bell violation](src/E8Action/Entanglement.lean#L299), [conservation laws](src/E8Action/RestPhaseBridge.lean#L166), [energy conservation](src/E8Action/RestPhaseBridge.lean#L177), [optical theorem](src/E8Action/InclusiveRate.lean#L83), [electron g = 2](src/E8Action/RunningResponse.lean#L50), [three generations](src/E8Action/Generations.lean#L38)
   * Space and fields: [speed limit](src/E8Action/DiscreteCausal.lean#L87), [hidden lattice grid](src/E8Action/D4Isotropy.lean#L53), [gauge invariance](src/E8Action/GaugeInvariance.lean#L62), [Gauss's law](src/E8Action/DipoleProbe.lean#L79), [Coulomb's 1/r](src/E8Action/CubicGreenTail.lean#L1856), [Faraday's law](src/E8Action/MaxwellLattice.lean#L144), [no magnetic charge](src/E8Action/MaxwellLattice.lean#L122), [Ampère's law](src/E8Action/TimeSign.lean#L320)
   * Feynman diagrams: [charge conservation](src/E8Action/Link/LinkWorld.lean#L52), [vertex and propagator](src/E8Action/SpinorVertex.lean#L60), [Ward identity](src/E8Action/LoopWard.lean#L43), [Compton scattering](src/E8Action/Compton.lean#L48), [W exchange](src/E8Action/WeakVertex.lean#L82)
 * [E8 Constants](src/E8Constants): PM's substrate partitioning (constants: [fine-structure α](src/E8Substrate/DerivedParameters.lean#L78), [strong coupling α_s](src/E8Constants/CurrentConstants.lean#L17), [weak mixing sin²θ_W](src/E8Constants/CertifiedConstants.lean#L31), [scalar quartic λ](src/E8Constants/CertifiedConstants.lean#L35), [electron Yukawa y_e](src/E8Constants/CurrentConstants.lean#L25), [Higgs VEV v](src/E8Constants/ElectroweakBounds.lean#L16), [Higgs mass m_H](src/E8Constants/ElectroweakBounds.lean#L31), [Fermi constant G_F](src/E8Constants/ElectroweakBounds.lean#L43), gauge couplings [g_W²](src/E8Constants/ElectroweakBounds.lean#L55), [g_Y²](src/E8Constants/ElectroweakBounds.lean#L62), [g_3²](src/E8Constants/ElectroweakBounds.lean#L69))
   * Also: [Standard Model charges](src/E8Constants/CarrierRepresentation.lean#L137), [anomaly cancellation](src/E8Constants/ChiralAnomalies.lean#L36), [no strong CP violation](src/E8Constants/ThetaBarSelection.lean#L67), [asymptotic freedom](src/E8Constants/RunningDerived.lean#L41), [charge screening](src/E8Constants/RunningDerived.lean#L60), [photon and Z couplings](src/E8Constants/NeutralCurrent.lean#L33) and their [mixing](src/E8Constants/NeutralCurrent.lean#L39)
 * [E8 Transitions](src/E8Transitions): How one node becomes two: how it forms, divides, binds or decays. Two light waves [make a matter pair](src/E8Transitions/SilentPair.lean#L160), which [flies apart](src/E8Transitions/LinkPair.lean#L259), [stays bound](src/E8Transitions/BoundPair.lean#L66), or [ends as light](src/E8Transitions/OutForGood.lean#L467). Also how [charges emit light](src/E8Transitions/Emission.lean#L146), and [exponential decay](src/E8Transitions/HowFast.lean#L389). See also [Coulomb exchange](src/E8Transitions/OneNumber.lean#L103), [a slow charge keeps going](src/E8Transitions/LightSpeed.lean#L117), [one light wave can't make a pair](src/E8Transitions/LightSpeed.lean#L185).
 * [E8 Transfer](src/E8Transfer): PM's [three transfer modes](src/PersistenceMechanics/InformationTransfer.lean#L50) (conduction, promotion, jump).  How information crosses between nodes of the E8 substrate: This covers [direct hops](src/E8Transfer/ReferenceRouting.lean#L48), [passing through a node](src/E8Transfer/NodeElimination.lean#L38) (the effective coupling left when you remove it, as with a heavy exchanged particle), and [tunnelling between walls](src/E8Transfer/WallTransfer.lean#L47). The quark and neutrino mixing angles build on it.

### PM applied to the E8 Node to get Particles
 * [Particle Substrate](src/ParticleSubstrate): Each E8 node is a reversible cellular automaton transferring information between nodes (OR, AND), clock symmetry, graded spin lift and the Wilson-root walk; node registration, records and decay.
   * [CPT](src/ParticleSubstrate/Inversion.lean#L101)
 * [Particle Action](src/ParticleAction): Carrier catalogue, labels and generation geometry.
   * [Color confinement](src/ParticleAction/ColourConfinement.lean#L323), [photon helicity ±1](src/ParticleAction/GaugeModes.lean#L174)
 * [Particle Constants](src/ParticleConstants): Fermion-sector partition coefficients: Tier Ladder subsystems.
   * Mass ratios: [muon](src/ParticleConstants/RowTemplate.lean#L266), [tau](src/ParticleConstants/RowTemplate.lean#L271), [top](src/ParticleConstants/TopReserve.lean#L150), [up/down](src/ParticleConstants/LightPair.lean#L234), [strange/down](src/ParticleConstants/LightPair.lean#L236), [charm/strange](src/ParticleConstants/RowTemplate.lean#L385), [bottom/charm](src/ParticleConstants/RowTemplate.lean#L388)
 * [Particle Transitions](src/ParticleTransitions): Decays on the Tier Ladder rows: decay registry, muon width, tau leptonic widths and QED Loops.
   * [Muon decay](src/ParticleTransitions/WExchangeRate.lean#L33) and [muon lifetime](src/ParticleTransitions/MuonDecay.lean#L875), [tau to electron or muon](src/ParticleTransitions/TauLeptonic.lean#L190), [top decay to W and b](src/ParticleTransitions/TopWidth.lean#L89), [the electron is stable](src/ParticleTransitions/ElectronThreshold.lean#L135)
 * [Particle Transfer](src/ParticleTransfer): Particle's information crosses between generations: each transfer moves the whole record packet by one of three routes through the node. Flavor (the CKM and PMNS matrices) is its readout.
   * Quarks: [Cabibbo angle](src/ParticleTransfer/Values.lean#L116), [V_ub](src/ParticleTransfer/Values.lean#L117), [V_cb](src/ParticleTransfer/Values.lean#L118), [CP phase](src/ParticleTransfer/Values.lean#L124), [CP violation J](src/ParticleTransfer/Values.lean#L70), [unitarity triangle](src/ParticleTransfer/UnitarityTriangle.lean#L53)
   * Neutrinos: [mixing angles](src/ParticleTransfer/Values.lean#L129), [CP violation J](src/ParticleTransfer/Values.lean#L135), [PMNS unitarity](src/ParticleTransfer/PMNS.lean#L70)

### PM applied on Particle to get Hadrons
 * [Hadron Substrate](src/HadronSubstrate): What a hadron is: composites of catalogue objects, the nucleon systems on the colour axes, minimum room, the one-cycle causal cone, and the counts a composite reads (line, cell, spin-flavour, axial, channel shares, strange register).
   * [Spin-flavor 5/3](src/HadronSubstrate/AxialCount.lean#L92)

*Status*: Lean above this line has derivations in place with minor todos or work to support what comes below, below this line is currently partially done or drafts.

 * [Hadron Action](src/HadronAction): The composite's own execution: closure and charge switches, hold and covering, the closed hold, the nucleon as parts + binding + interface + whole, and the records an event moves.
   * [Three quarks are one whole](src/HadronAction/AnyBaryon.lean#L45), [quark and antiquark are one whole](src/HadronAction/PairPillars.lean#L79), [a turn of the filled waves is free without quark mass](src/HadronAction/FilledWaves.lean#L83) (why the pion is light)
 * [Hadron Constants](src/HadronConstants): Masses and spectrum: the proton, neutron, pion and kaon ledgers as template + rest, the nucleon ledger by system rows, the pair spin price, magnetic shares.
   * Masses: [proton](src/HadronConstants/CompositeMasses.lean#L65), [neutron](src/HadronConstants/CompositeMasses.lean#L72), pions [π⁺](src/HadronConstants/CompositeMasses.lean#L123) and [π⁰](src/HadronConstants/CompositeMasses.lean#L106), kaons [K⁺](src/HadronConstants/CompositeMasses.lean#L141) and [K⁰](src/HadronConstants/CompositeMasses.lean#L132)
   * Also: [proton radius](src/HadronConstants/CompositeMasses.lean#L159), [Coleman–Glashow relation](src/HadronConstants/ColemanGlashow.lean#L27)
 * [Hadron Transitions](src/HadronTransitions): One hadron becomes its products: species decay ledger, channel class, neutron, pion and kaon widths and lifetimes, f_π, f_K, g_A from the pion cloud, the tau's hadronic width.
   * [The proton is held](src/HadronTransitions/OpenChannel.lean#L361) and [the free neutron is not](src/HadronTransitions/OpenChannel.lean#L367), [neutral pion to two photons](src/HadronTransitions/NeutralPionWidth.lean#L117) (the loop factor is supplied, not derived)
 * [Hadron Transfer](src/HadronTransfer): Information transfer between hadrons (nucleon–nucleon).

### PM applied on Hadrons to get Atoms
 * [Atom Substrate](src/AtomSubstrate): What a nucleus and an atom are before any price: proton, neutron and electron counts, charges, shell sizes, and the links in small groups.
 * [Atoms](src/PMAtoms): Further recursive systems: nucleus (the shape is sort of like chemistry), shell, atom (e8p has full periodic table list of particles that can persist)
 * [Cosmology](src/PMCosmology):  What atoms fill the growing E8 substrate: dark to ordinary matter, when matter overtakes light, and the baryon excess.

Todo:

I need to write a better overview, but as a placeholder here is my blog from April 2026 which walks through the layers at a high level.
https://metamagic.substack.com/p/persistence-mechanics-and-the-quantum-vacuum

I also have these three draft papers which provide a narrative walkthrough of the majority of the Persistent E8Substrate/Action/Constants, but was done before I converted everything to Lean and found and fixed some errors.  I need to update it to match the Lean, but starting from scratch I would skim over these and then jump to the Lean for the validated math. The rest of the narratives are a giant pile of notes.

* https://github.com/meta-r0ze/PM_Quantum_Vacuum_I
* https://github.com/meta-r0ze/PM_Quantum_Vacuum_II
* https://github.com/meta-r0ze/PM_Quantum_Vacuum_III

## Results / Predictions

Beyond the fact that applying PM recursively resulted in the same shape of physics, the Lean proofs generate values that can be compared against the Standard Model, known physics equations, and experimental constants. This can be seen via tools/e8p (aka E8-Persistence), which can output all or any specific Lean values alongside the matching experimental reference.

A copy of the current output can be viewed here: [tools/e8p/e8p_output.txt](tools/e8p/e8p_output.txt).  This includes the formulas for each value and the lean files with the derivations to back it up.

Every value has a Lean proof chain that can also be outputted:

```sh
./build.sh e8p
./.lake/build/bin/e8p --only=alpha_inv
./.lake/build/bin/e8p --derivation alpha_inv --depth 2
```

Some other examples (see complete list in the e8p output) include:
 * E8Constants: fermi_constant or higgs_mass
 * ParticleConstants: muon_ratio
 * ParticleTransfer: cabibbo

## Audit

To have e8p only generate the audits for some or all of the results use --audit

To run the lean audits which rejects unapproved axioms, including proof dependencies on sorry, etc
```sh
./build.sh audit
```

For a source and derivation review, an AI can be passed the tools/ai_lint.txt


## Atoms

The Lean proofs go from quantum mechanics to classical mechanics and so you can output information about atoms.

- `e8p --shells` prints the nuclear shell closures
- `e8p --masses=6,6` outputs the carbon-12 mass ledger
- `e8p --periodic-table` outputs the persistent atomic configurations.

# Explore using your AI

You can point your AI at this repo without compiling the Lean and ask questions like:

 * Give me an overview of how the systems stack from persistence.
 * How does Persistence Mechanics concepts (D = cKf, the six pillars, and survival filtering) constrain the specific substrate parameters and equations, rather than just naming them?
 * Why E8? Walk me through the substrate argument in `src/E8Substrate/OVERVIEW.md` at a college freshman level and how there are zero choices.
 * Walk me through alpha^-1, how do I output its derivation with e8p?
 * Explain how KAutomaton fits the Wolfram Physics cellular automata project
 * Why does this substrate have three generations of matter?
 * Can this make falsifiable predictions, how many?
 * Can you create a new proof to contribute back?
 * What is the E8 Substrate equivalent and answers to these: the origin of mass, constancy of c, quantum phase, matter/radiation split, a hard UV cutoff at ν=16, the hierarchy problem, equivalence principle, dark energy (Λ), and gravity/Standard Model unification? You can refer to the paper 2 narrative, but explain it using the Lean proofs.
 * Does this cross the "too many coincidences and suggests further investigation" line?

# Documentation map

Each module under `src/` has three documents with separate jobs:

```text
README.md           build, layout and import boundary
OVERVIEW.md         what is checked, with theorem entry points
TODO.md  what remains open and roadmap for additions
```

Various examples are found in the source such as how a lattice gives continuum results, and when it does not, is explained in
[`src/ParticleTransitions/PolarMeasure.lean`](src/ParticleTransitions/PolarMeasure.lean).

# AI usage disclaimer

I used AI to convert my papers applying PM to the vacuum, their logic and original code to Lean and to fill in the gaps presented. The E8 substrate was done to near completion before this conversion. While AI inserted itself in some of the commit messages I explicitly have used many different models. The vast majority of the Lean was done via "previous generation" and flash models.
