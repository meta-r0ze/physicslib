This repository contains Lean proofs for the Physics application of Persistence Mechanics.

# Overview

Persistence Mechanics describes the basic mechanics for any complex system that persists.  More about persistence mechanics can be found here: https://github.com/meta-r0ze/Persistence-Mechanics 

The premise is simple: if the universe persists, its substrate and dynamics must satisfy the structural and informational constraints of Persistence Mechanics without hand-inserted Standard Model constants, equations, or free parameters.  We test that here.

The result is an informational-theoretic dual to the Standard Model. The Lean proofs are as followed, each building on what comes before it.

The core Lean proofs for persistence mechanics
 * [Persistence Mechanics](src/PersistenceMechanics): survival/hazard, selection

PM applied to the Vacuum
 * [Substrate](src/PMSubstrate): PM to the vacuum to derive the E8 lattice with its split on D4, clock 43, invariants, etc.
 * [Action](src/PMAction): PM dynamics on the substrate to get the Lagrangian and General Relativity and gauge/scalar transport.
 * [Constants](src/PMConstants): The properties of substrate partitioning (constants: fine-structure α, strong coupling α_s, weak mixing sin²θ_W, scalar quartic λ, electron Yukawa y_e, Higgs VEV v, Higgs mass m_H, Fermi constant G_F, gauge couplings g_W², g_Y², g_3²)

PM applied to the E8 substrate action
 * [KAutomaton](src/PMKAutomaton): Each E8 node behaves like a reversible cellular automaton transferring information between nodes.(they can do: OR, AND), clock symmetry, graded spin lift and the Wilson-root walk; node registration, records and decay.
 * [Fermion Constants](src/PMFermionConstants): Fermion-sector partition coefficients: Tier Ladder subsystems, rows and permanent v1/v2 records.
 * [Elementary Particles](src/PMElementaryParticles): Carrier catalogue, labels and generation geometry; stability and the mass-free decay machinery. The Tier Ladder lives in PMFermionConstants.
 * [Elementary Particle Decays](src/PMElementaryParticlesDecay): Lepton decays on the Tier Ladder rows: decay registry, muon width, tau leptonic widths and QED Loops.
 * [Flavor](src/PMFlavor): Information transfer (flavor mixing, wall spectra, propagation)
 
PM applied on top of the Tier Ladder
 * [Hadrons](src/PMHadrons): Composites systems: proton, neutron, etc. Their mass and decays.
 * [Atoms](src/PMAtoms): Further recursive systems: nucleus (the shape is sort of like chemistry), shell, atom (e8p has full periodic table list of particles that can persist)

Looking at the E8 Substrate lifespan
 * [Cosmology](src/PMCosmology): The lifetime of the substrate systems (expansion of the universe equations, etc)

None of this came from searching over combinations or adjusting dials; it comes from following persistence, its constraints, and the geometry. Either this is onto something real or it is a remarkably productive mathematical trick. For now, treat it as an open hypothesis backed by inspectable Lean proofs and falsifiable predictions.

Todo: need to write a better overview, but as a placeholder here is my blog summary from April 2026 which walks through the layers at a high level.
https://metamagic.substack.com/p/persistence-mechanics-and-the-quantum-vacuum

# Results

Beyond the fact that applying PM recursively resulted in the same shape of physics, the Lean proofs generate values that can be compared against the Standard Model, known physics equations, and experimental constants. This can be seen via tools/e8p, which can output all or any specific Lean values alongside the matching experimental reference.

The full list of values can be seen here: [e8p.txt](tools/e8p/e8p_output.txt)

Example:
- **1836.152673444–1836.152673445** The Lean proton/electron mass ratio
- **1836.152673426 ± 0.000000032** The experimental reference 

Every value has a Lean proof chain that can be outputted:

```sh
./build.sh e8p
./.lake/build/bin/e8p --only=proton_ratio
./.lake/build/bin/e8p --derivation proton_ratio --depth 2
```

## Audit
e8p can also generate audits for some or all of the results with --audit

| Selection | Scored comparisons | χ² | Reduced χ² |
|---|---:|---:|---:|
| Constants | 7 | 2.031 | 0.290 |

## Atoms

The lean proofs go from quantum mechanics to classical mechanics and so you can output information about atoms.

- `e8p --shells` prints the nuclear shell closures
- `e8p --masses=6,6` outputs the carbon-12 mass ledger
- `e8p --periodic-table` outputs the persistent atomic configurations.


# Explore using your AI

You can point your AI at this repo without compiling the Lean and ask questions like:

 * Does this cross the "too many coincidences and requires further investigation" line?
 * Give me an overview of how the systems stack from persistence through the E8 system followed by elementary particles, hadrons, nucleus, shell, and atoms
 * Give me a dependency-ordered map of the Lean libraries and `e8p`, and say in one sentence what each one owns.
 * Why E8? Walk me through the substrate argument in `src/PMSubstrate/OVERVIEW.md` and the `Research/` alternatives. What is forced, and what is assumed?
 * Why does this substrate have three generations of matter?
 * How does the muon width and lifetime come out of `PMElementaryParticles`?
 * Can this make falsifiable prediction, how many?
 * Can you create a new proof to contribute back?

# Documentation map

Each module under `src/` has three documents with separate jobs:

```text
README.md           build, layout and import boundary
OVERVIEW.md         what is checked, with theorem entry points
TODO.md  what remains open from the paper conversions and roadmap for additions
```

How a lattice gives continuum results, and when it does not, is explained in
[`src/PMElementaryParticlesDecay/PolarMeasure.lean`](src/PMElementaryParticlesDecay/PolarMeasure.lean).

For a more English background, it is helpful to clone the following older draft repositories and place them where the AI can access them.
https://github.com/meta-r0ze/Persistence-Mechanics
https://github.com/meta-r0ze/PM_Quantum_Vacuum_I
https://github.com/meta-r0ze/PM_Quantum_Vacuum_II
https://github.com/meta-r0ze/PM_Quantum_Vacuum_III
https://github.com/meta-r0ze/PM_Quantum_Vacuum_IV
https://github.com/meta-r0ze/PM_Quantum_Vacuum_V
https://github.com/meta-r0ze/PM_Quantum_Vacuum_VI
