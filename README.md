This repository contains Lean proofs for the Physics application of Persistence Mechanics.

# Overview

Persistence Mechanics describes the basic mechanics for any complex system that persists. The paper on Persistence Mechanics can be found here: https://github.com/meta-r0ze/Persistence-Mechanics.

This repository is a playground for testing the limits of Persistence Mechanics in an environment where there is no outside influence (aka a vacuum structure), to see what structure emerges. PM describes the attributes of systems that can persist which we use to filter out candidates that can't or list the only thing that can. The goal is to not insert experimental Standard Model constant values, equations, or free parameters and instead only satisfies the structural and informational constraints of Persistence Mechanics. This is done recursively in Lean, keeping a traceable dependency chain back to the PM axioms. We then compare the output to the Standard Model and experimental physics values.

The result preserves EFT's working structure while proposing values for constants and structural gaps from persistence alone. It is an open, falsifiable hypothesis for a candidate information-theoretic dual to the Standard Model, not a replacement. Persistence Mechanics' primary addition to obtain this result is starting from the requirement that the universe persists.

## Lean src/ overview

The Lean modules are as follows, each building on what comes before it. When something in or on the substrate matches something from Physics, the standard name is used for readability.

### Lean proofs for Persistence Mechanics
 * [Persistence Mechanics](src/PersistenceMechanics): survival/hazard, selection, etc

We then solve like we do for other PM systems: the substrate, its action, constants, transitions and transfers.

### PM applied to the Vacuum to get E8
 * [E8 Substrate](src/E8Substrate): PM's Six pillars on the vacuum giving the E8 lattice with its split on D4 and constrained attributes (Δ = 43, ν = 16, σ = 5, χ = 2, D = 4). Note: only E8 persists by itself ([proof](src/E8Substrate/Vacuum.lean#L166)). Rank 10 [isn't even an option](src/E8Substrate/VacuumIndependence.lean#L273), and rank 16 [gives two choices](src/E8Substrate/VacuumIndependence.lean#L264), E8×E8 and D16⁺, with nothing inside to pick one (sorry not sorry, heterotic string theory).
 * [E8 Action](src/E8Action): PM's OperatorAction on the substrate resulting in operational Lagrangian that is analogous to both the Lagrangian and General Relativity.
 * [E8 Constants](src/E8Constants): PM's substrate partitioning (constants: fine-structure α, strong coupling α_s, weak mixing sin²θ_W, scalar quartic λ, electron Yukawa y_e, Higgs VEV v, Higgs mass m_H, Fermi constant G_F, gauge couplings g_W², g_Y², g_3²)
 * [E8 Transitions](src/E8Transitions): How one node becomes two: how it forms, divides, binds or decays. Two light waves make a matter pair, which flies apart, stays bound, or ends as light. Also how charges emit light, and exponential decay.
 * [E8 Transfer](src/E8Transfer): PM's three transfer modes (conduction, promotion, jump).  How information crosses between nodes of the E8 substrate: This covers direct hops, passing through a node (the effective coupling left when you remove it, as with a heavy exchanged particle), and tunnelling between walls. The quark and neutrino mixing angles build on it.

### PM applied to the E8 Node to get Particles
 * [Particle Substrate](src/ParticleSubstrate): Each E8 node is a reversible cellular automaton transferring information between nodes (OR, AND), clock symmetry, graded spin lift and the Wilson-root walk; node registration, records and decay.
 * [Particle Action](src/ParticleAction): Carrier catalogue, labels and generation geometry.
 * [Particle Constants](src/ParticleConstants): Fermion-sector partition coefficients: Tier Ladder subsystems.
 * [Particle Transitions](src/ParticleTransitions): Decays on the Tier Ladder rows: decay registry, muon width, tau leptonic widths and QED Loops.
 * [Particle Transfer](src/ParticleTransfer): Particle's information crosses between generations: each transfer moves the whole record packet by one of three routes through the node. Flavor (the CKM and PMNS matrices) is its readout.

### PM applied on Particle to get Hadrons
 * [Hadron Substrate](src/HadronSubstrate): What a hadron is: composites of catalogue objects, the nucleon systems on the colour axes, minimum room, the one-cycle causal cone, and the counts a composite reads (line, cell, spin-flavour, axial, channel shares, strange register).

*Status*: Lean above this line has derivations in place with minor todos or work to support what comes below, below this line is currently partially done or drafts.

 * [Hadron Action](src/HadronAction): The composite's own execution: closure and charge switches, hold and covering, the closed hold, the nucleon as parts + binding + interface + whole, and the records an event moves.
 * [Hadron Constants](src/HadronConstants): Masses and spectrum: the proton, neutron, pion and kaon ledgers as template + rest, the nucleon ledger by system rows, the pair spin price, magnetic shares.
 * [Hadron Transitions](src/HadronTransitions): One hadron becomes its products: species decay ledger, channel class, neutron, pion and kaon widths and lifetimes, f_π, f_K, g_A from the pion cloud, the tau's hadronic width.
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

## Familiar Physics Counterparts

Cascading Persistence Mechanics across these substrates produces formal analogues, limiting forms, and structural counterparts to familiar results in the Standard Model, effective field theory, and general relativity. Here is a selection:

**Action, conservation and time**
* [Least cost wins](src/PersistenceMechanics/Selection.lean#L77): histories that cost more per unit time vanish from what survives.
* [Why decay is exponential](src/PersistenceMechanics/HazardForm.lean#L109): it's the only survival law with no memory, where more exposure never helps.
* [Everything finite returns](src/PersistenceMechanics/Distinguishability.lean#L99): a finite system that never merges two states must come back to where it started.
* [No infinite rush](src/PersistenceMechanics/Pillars.lean#L154): if every step takes some minimum time, only finitely many fit in any interval.

**Quantum behavior**
* [Born rule](src/E8Action/ReadoutRule.lean#L149): probability is amplitude squared. It's the only readout that adds up, never decreases with amplitude, and doesn't change under rotation.
* [A full turn flips the sign](src/E8Action/CarrierStatistics.lean#L55): rotating a carrier by 360° gives −1. It takes 720° to get back.
* [Pauli exclusion](src/E8Action/CarrierStatistics.lean#L133): two identical carriers can't share a slot (given that swapping them flips the sign).
* [Entangled pairs](src/E8Action/Entanglement.lean#L138): two carriers sharing a mode must have opposite spins, in a single entangled state (given that swapping them flips the sign).
* [Bell violation](src/E8Action/Entanglement.lean#L299): that pair reaches 2√2, and no answers agreed in advance can pass 2.

**Space, time and matter**
* [One time dimension](src/E8Substrate/DerivedParameters.lean#L32): requiring a built-in complex phase leaves one time and three space directions, up to sign convention.
* [A speed limit](src/E8Action/DiscreteCausal.lean#L87): nothing reaches past its neighbors in one tick.
* [The lattice hides its grid](src/E8Action/D4Isotropy.lean#L53): its directions look perfectly round through fourth order. [A cubic grid fails this test](src/E8Action/D4Isotropy.lean#L97).
* [Dirac equation](src/E8Action/Dirac.lean#L38): a first-order Hamiltonian has E² = p² + m² exactly when it has Dirac's algebra.
* [Electron g = 2](src/E8Action/RunningResponse.lean#L50): the leading magnetic response of spin falls out of that algebra.
* [CPT](src/ParticleSubstrate/Inversion.lean#L101): flip space, reverse the links and run time backwards, and a fermion line is unchanged in any gauge field.
* [Schwarzschild gravity](src/E8Action/CapacityMetric.lean#L404): a mass uses up local capacity, and the resulting geometry solves Einstein's vacuum equations exactly (given that clocks slow as much as radial distance stretches).
* [Black hole horizon](src/E8Action/CapacityMetric.lean#L437): outward light stops exactly where capacity is full.
* [Symmetry gives conservation](src/E8Action/RestPhaseBridge.lean#L166): anything that commutes with the update keeps its value forever. [Energy](src/E8Action/RestPhaseBridge.lean#L177) is one case.
* [A cosmological constant](src/E8Action/CapacityMetric.lean#L370): Einstein's equations with Λ. A closed lattice [has to balance its mass](src/E8Action/CapacityMetric.lean#L449), which makes that term positive.
* [Ampère's law in real time](src/E8Action/TimeSign.lean#L320): time's minus sign, which gives light waves, is the only one where every wave persists (reading the field equation as the rule that moves time forward).
* [Gravitational waves](src/E8Action/LinearGravity.lean#L821): exactly two, at light speed. [Einstein's linear equations](src/E8Action/LinearGravity.lean#L584) are the only quadratic cost left (given that relabelling the sites costs nothing).

**Forces**
* [Yang–Mills](src/E8Action/LatticeSiteAction.lean#L189): the D4 lattice action converges to the classical Yang–Mills action.
* [Gauge invariance](src/E8Action/GaugeInvariance.lean#L62): exact on the lattice, not only in the limit.
* [Gauss's law](src/E8Action/DipoleProbe.lean#L79): every surface separating two charges carries the same flux.
* [Coulomb's 1/r](src/E8Action/CubicGreenTail.lean#L1856): the lattice potential falls off as 1/(4πr), proved along an axis of an infinite cubic lattice.
* [Color confinement](src/ParticleAction/ColourConfinement.lean#L323): a lone colored object can't persist, because its field costs more than any budget.
* [Asymptotic freedom](src/E8Constants/RunningDerived.lean#L41): the strong force weakens at short distance for up to 16 quark flavors, and it's the gluon's spin that does it.
* [Maxwell's action](src/E8Action/GaugeContinuum.lean#L98): the lattice gauge cost becomes the electromagnetic action at small spacing.
* [Ward identity](src/E8Action/LoopWard.lean#L43): the charge bookkeeping of quantum electrodynamics holds exactly for the loop, not only approximately.
* [Optical theorem](src/E8Action/InclusiveRate.lean#L83): what a state loses equals the total going into every final state.
* [One Higgs-like link](src/E8Constants/SectorLinks.lean#L39): all four mass links carry one unit of charge, so one field can carry them all.
* [Faraday's law](src/E8Action/MaxwellLattice.lean#L144) and [no magnetic charge](src/E8Action/MaxwellLattice.lean#L122): exact on the lattice for every field.

**Particles**
* [Standard Model charges](src/E8Constants/CarrierRepresentation.lean#L137): the hypercharge table, given a lepton charge of −1 and one unit of charge per link.
* [Anomaly cancellation](src/E8Constants/ChiralAnomalies.lean#L36): the cubic anomaly also cancels, without being assumed.
* [Three generations](src/E8Action/Generations.lean#L38): there are exactly three ways to pair the lattice's classes (reading a pair as a generation is ours).
* [No strong CP violation](src/E8Constants/ThetaBarSelection.lean#L67): the vacuum with θ̄ = 0 costs strictly less than any other (given contributions from windings 0 and 1).

**Quantum electrodynamics (QED / Feynman diagrams)**
* [Charge conservation at a hop](src/E8Action/Link/LinkWorld.lean#L52) [and for the whole step](src/E8Action/Link/LinkWorld.lean#L74): a matter hop moves charge along its link, so Gauss's law changes by exactly the charge entering and leaving the vertex.
* [Vertex and propagator at tree level](src/E8Action/SpinorVertex.lean#L60): the contracted photon insertion between two propagators is exactly their difference (given both propagators exist).
* [Compton scattering](src/E8Action/Compton.lean#L48): the two tree diagrams cancel when the outgoing photon is replaced by its own momentum (given on-shell external states, invertible intermediate propagators, and the same vertex for the other photon in both diagrams).
* [Coulomb exchange](src/E8Transitions/OneNumber.lean#L103): the part of the field cost shared by two opposite charges at rest is the lattice Coulomb potential between them.
* [A slow charge does not stop by giving off light](src/E8Transitions/LightSpeed.lean#L117): what is left at rest and the light together would need at least all the energy it has (given motion along an axis and a momentum that is small for its mass). [A fast enough one can give off light](src/E8Transitions/Emission.lean#L146).
* [Two photons make a pair](src/E8Transitions/SilentPair.lean#L160) [and one light has too little energy](src/E8Transitions/LightSpeed.lean#L185): two head-on light waves can turn into a pair of matter waves, while one light wave always has less energy than the pair (along an axis).
* [W exchange](src/E8Action/WeakVertex.lean#L82): the tree amplitude with the full unitary-gauge W propagator tends to the four-fermion V−A vertex as momentum transfer goes to zero (given nonzero W mass).
* [Muon decay](src/ParticleTransitions/WExchangeRate.lean#L31): W exchange at zero momentum transfer gives the spin-averaged V−A squared amplitude 64 G_F²(p·k̄)(p_e·k) (given on-shell external spinor bases).
* [Top decay to W and b](src/ParticleTransitions/TopWidth.lean#L89): the spin-averaged squared amplitude in the top rest frame is g²(m²−M²)(m²+2M²)/(4M²) (given a massless b and the W polarization sum).
* [Photon and Z couplings](src/E8Constants/NeutralCurrent.lean#L33) [mixed](src/E8Constants/NeutralCurrent.lean#L39): the neutral mass form's massless direction gives the photon coupling eQ, and its orthogonal massive direction gives N(T₃−s²Q) (given the neutral mass form and mixing).
* [Loops of matter screen charge](src/E8Constants/RunningDerived.lean#L60): active charged matter makes the Abelian one-loop coefficient negative (given the derived spin-1/2 and spin-0 terms).
* [Neutral pion to two photons](src/HadronTransitions/NeutralPionWidth.lean#L117): the anomaly coefficient is N_c(Q_u²−Q_d²) = 1, so the width has its standard form (given the standard triangle-loop factor and E8 inputs; the loop factor is supplied, not derived).

**And the math underneath**
* [E8 is unique](src/E8Substrate/E8Unique.lean#L446): there's only one even unimodular lattice in 8 dimensions.
* [Why 43](src/E8Substrate/Clock.lean#L357): it's the smallest clock of at least 32 ticks with only one possible shape.

**All of these rest on this root Lean proof from the Persistence Mechanics paper:**
* [Distinguishability](src/PersistenceMechanics/Distinguishability.lean): defines persistence as distinguishability across occurrences.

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
