This repository contains Lean proofs for the Physics application of Persistence Mechanics.

# Overview

Persistence Mechanics describes the basic mechanics for any complex system that persists.  More about Persistence Mechanics can be found here: https://github.com/meta-r0ze/Persistence-Mechanics.

This repository tests the premise that the universe persists and thus its substrate and dynamics must satisfy the structural and informational constraints of Persistence Mechanics without inserting Standard Model constants, equations, free parameters, or searching over combinations. We formalize that here from the vacuum up using Lean and then compare the output to experimental values.

The result is an information-theoretic dual to the Standard Model. This does not replace EFT, but is an open hypothesis addressing its unsolved areas, backed by inspectable Lean proofs and falsifiable predictions.

## Lean src/ overview

The Lean proofs are as follows, each building on what comes before it. When something in or on the substrate matches something from Physics, the standard name is used for readability. 

### Lean proofs for Persistence Mechanics
 * [Persistence Mechanics](src/PersistenceMechanics): survival/hazard, selection

### PM applied to the Vacuum to get E8
 * [E8 Substrate](src/E8Substrate): PM's Six pillars on the vacuum giving the E8 lattice with its split on D4, clock 43, invariants, etc.
 * [E8 Action](src/E8Action): PM's OperatorAction on the substrate resulting in both the Lagrangian and General Relativity and gauge/scalar transport.
 * [E8 Constants](src/E8Constants): PM's substrate partitioning (constants: fine-structure α, strong coupling α_s, weak mixing sin²θ_W, scalar quartic λ, electron Yukawa y_e, Higgs VEV v, Higgs mass m_H, Fermi constant G_F, gauge couplings g_W², g_Y², g_3²)
 * [E8 Transfer](src/E8Transfer): PM's three transfer modes (conduction, promotion, jump).  How information crosses between nodes of the E8 substrate: node elimination, routes through or around the reference, transfer across a wall and its phase, and transfer rates.

Draft paper write ups of these can be found here which provide a more narrative walkthrough.  Note that the Lean is more complete (being Lean) than the text.

* https://github.com/meta-r0ze/PM_Quantum_Vacuum_I
* https://github.com/meta-r0ze/PM_Quantum_Vacuum_II
* https://github.com/meta-r0ze/PM_Quantum_Vacuum_III

### PM applied to the E8 to get Particles
 * [Particle Substrate](src/ParticleSubstrate): Each E8 node is a reversible cellular automaton transferring information between nodes (OR, AND), clock symmetry, graded spin lift and the Wilson-root walk; node registration, records and decay.
 * [Particle Action](src/ParticleAction): Carrier catalogue, labels and generation geometry.
 * [Particle Constants](src/ParticleConstants): Fermion-sector partition coefficients: Tier Ladder subsystems.
 * [Particle Transitions](src/ParticleTransitions): Decays on the Tier Ladder rows: decay registry, muon width, tau leptonic widths and QED Loops.
 * [Particle Transfer](src/ParticleTransfer): Particle's information crosses between generations: each transfer moves the whole record packet by one of three routes through the node. Flavor (the CKM and PMNS matrices) is its readout.

### PM applied on Particle to get Hadrons
 * [Hadron Substrate](src/HadronSubstrate): What a hadron is: composites of catalogue objects, the nucleon systems on the colour axes, minimum room, the one-cycle causal cone, and the counts a composite reads (line, cell, spin-flavour, axial, channel shares, strange register).

**Status.** The main derivations through Hadron Substrate are in place. Work from Hadron Action onward is more exploratory. Open proof steps and numerical discrepancies remain on both sides of this line. Experimental values can guide the search. A result counts as derived from PM only when the proof traces back to PM and the stated substrate facts. A fit or an extra assumption remains open, even when the number agrees. We revisit gaps as results elsewhere in the tower become available. See [SCOPE](SCOPE.md) and each library’s TODO for the current gaps.

 * [Hadron Action](src/HadronAction): The composite's own execution: closure and charge switches, hold and covering, the closed hold, the nucleon as parts + binding + interface + whole, and the records an event moves.
 * [Hadron Constants](src/HadronConstants): Masses and spectrum: the proton, neutron, pion and kaon ledgers as template + rest, the nucleon ledger by system rows, the pair spin price, magnetic shares.
 * [Hadron Transitions](src/HadronTransitions): One hadron becomes its products: species decay ledger, channel class, neutron, pion and kaon widths and lifetimes, f_π, f_K, g_A from the pion cloud, the tau's hadronic width.
 * [Hadron Transfer](src/HadronTransfer): Information transfer between hadrons (nucleon–nucleon).

### PM applied on Hadrons to get Atoms
 * [Atoms](src/PMAtoms): Further recursive systems: nucleus (the shape is sort of like chemistry), shell, atom (e8p has full periodic table list of particles that can persist)

### Looking at the E8 Substrate lifespan
 * [Cosmology](src/PMCosmology): The lifetime of the substrate systems (expansion of the universe equations, etc)

Todo: need to write a better overview, but as a placeholder here is my blog summary from April 2026 which walks through the layers at a high level.
https://metamagic.substack.com/p/persistence-mechanics-and-the-quantum-vacuum

# Results

Beyond the fact that applying PM recursively resulted in the same shape of physics, the Lean proofs generate values that can be compared against the Standard Model, known physics equations, and experimental constants. This can be seen via tools/e8p (aka E8-Persistence), which can output all or any specific Lean values alongside the matching experimental reference.

A copy of the current output can be viewed here: [tools/e8p/e8p_output.txt](tools/e8p/e8p_output.txt)

Every value has a Lean proof chain that can also be outputted:

```sh
./build.sh e8p
./.lake/build/bin/e8p --only=alpha_inv
./.lake/build/bin/e8p --derivation alpha_inv --depth 2
```

Some other excellent examples (see complete list in the e8p output) include:
 * E8Constants: fermi_constant or higgs_mass
 * ParticleConstants: muon_ratio
 * ParticleTransfer: cabibbo
 * PMHadrons: proton_ratio
 * PMHadronsDecay: f_pi_mev
 * PMCosmology: hubble_late and hubble_sigma

## Audit

To have e8p generate the audits for some or all of the results using --audit

| Selection | Scored comparisons | χ² | Reduced χ² |
|---|---:|---:|---:|
| E8Constants | 7 | 2.031 | 0.290 |
...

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
 * Does this cross the "too many coincidences and requires further investigation" line?

# Documentation map

Each module under `src/` has three documents with separate jobs:

```text
README.md           build, layout and import boundary
OVERVIEW.md         what is checked, with theorem entry points
TODO.md  what remains open and roadmap for additions
```

How a lattice gives continuum results, and when it does not, is explained in
[`src/ParticleTransitions/PolarMeasure.lean`](src/ParticleTransitions/PolarMeasure.lean).

# AI usage disclaimer

I used AI to convert my papers applying PM to the vacuum, their logic and original code to Lean and to fill in the gaps presented. The E8 substrate was done to near completion before this conversion. While AI inserted itself in some of the commit messages I explicitly have used many different models. The vast majority of the Lean was done via "previous generation" and flash models.
