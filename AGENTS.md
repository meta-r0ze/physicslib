# AGENTS.md

## What this repo is

Lean 4 formalization of **Persistence Mechanics** (PM) applied to the vacuum. PM forces the E8 lattice, and the libraries work out what E8 then has:
its action, constants, transitions and transfers, first for the vacuum and then for particles, hadrons and atoms. `e8p` prints the values beside
the measured ones.

- **The Lean source is the ground truth.** `README.md`, `OVERVIEW.md`, `TODO.md` and `SCOPE.md` are maps. If one disagrees with a theorem, the theorem wins.
  The papers were early drafts, and they are corrected from the proofs here.
- **First find what E8 has, then compare.** A measured value never decides a reading and never goes into a theorem.
- A new proof builds on the proofs that are here, or shows that something persists.

## Physics terms

**This is an E8 solution. We use the names of physics so that a reader knows where he is. A name is a label on an E8 object, and never a reason.**

A physics word is fine as a name (`gA`, `muon`, "Higgs link"). It is a slip if it does work: if a proof, a formula or a number is there because
"the weak force does this" or "the axial current is conserved". That is a premise with no row in SCOPE, and it hides what has to be derived. So:

1. **Say it first with no physics word**: what system persists, what one step does, what is read, and what it costs.
2. **Find or prove that operation on E8.**
3. **Then give the name**, in one line: "In standard terms this is ...".
4. If step 2 fails, the borrowed term is a premise. Put it in SCOPE, and in the table "Borrowed terms to replace" of the library's TODO.

| Said with physics words | Said with E8 | What this showed |
| --- | --- | --- |
| "`g_A` is how strongly the spin of a nucleon answers to the weak force" | A link reads one of the two walls of a quark and changes a label. How much spin it finds is how much of its bill the quark spends on its own hold (`E8Transitions.HeldSpin.kept`) | `g_A` is a question about what holds a quark, and not about a force. So work on the hold |
| "A pion couples to the axial current" | A pair with no colour turns the hold of a quark. A hop reads the slope of the turn by its spin, with one half (`E8Transitions.WallTurn`) | The one half is proved. What is left is one premise: that the pair is such a turn |

The hint can go the other way too. A known result of physics may say where to look. It may not say that we are done.

## Ground rules

- No `sorry`, `admit`, `axiom`, or `native_decide`. Use `decide +kernel`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed (`src/AuditStrict.lean`).
- No measured constant in a theorem statement. They belong in `tools/e8p/E8PConstants/Experimental.lean`.
- Keep the import order (below). `src/AuditDependencies.lean` rejects the rest.
- Do not edit `src/classification/`. It is vendored (Apache-2.0) with its own `Audit.lean`.
- With a theorem, update the `OVERVIEW.md` and `TODO.md` of its library. A new module goes into the list in that OVERVIEW, and into this file only if it is
  a place to start. Each library has `README.md`, `OVERVIEW.md` and `TODO.md` and no other md file. Read them before you change a module.
- After you move or rename a theorem run `python3 tools/readme_links.py`.
- Before you finish, build what you changed. If a statement, a bound or a value changed, build also what reads it (`grep` its name, or `./build.sh fast` for the later group).
- If you delete or rename a file, `grep` its name in `build.sh`, the md files and `tools/` first. `python3 tools/readme_links.py --check` finds tools that are gone.

## Build and check

```sh
./build.sh lean PMAtoms.TwoLedger   # typecheck one module. The quick check while you edit
./build.sh lean                     # typecheck your changed files
./build.sh fast PMAtoms.TwoLedger   # build one module (OLean only)
./build.sh fast E8                  # build a group: all E8 libraries. Also Particle, Hadron, or one library
./build.sh E8Action                 # build one library
./build.sh                          # build all, audits, e8p checks
./build.sh audit                    # axioms, imports, premises
./build.sh e8p                      # e8p and its checks
./build.sh prune                    # list build files of modules that are gone, --yes deletes them
```

Fast checks with no build: `python3 tools/library_level_check.py` (expect `upward edges: 0`), `tools/numeric_inputs.py`, `tools/comment_check.py`,
`tools/readme_links.py --check`. `./build.sh watch FILE` checks on each save. `FAST_OLD=1` skips dependency checks if imports are unchanged. Heavy
certificates that nothing imports belong in `PMChecks`, and only `full` builds it. If `lake` is not on `PATH`: `source ~/.elan/env`.

## Claims and premises

Lean checks that a conclusion follows. It does not check that a premise can be met, that a definition is what its name
says, or that a sentence says what the theorem says. Most errors in this repo came in there. So:

1. **Try each test on all the rivals.** If a test rules something out, show in the same module that the one you keep passes it.
2. **Give an example for each bundle of premises**, next to the structure and not a trivial one. `tools/Premises.lean` fails without one.
3. **Say what was supplied.** If a definition is a choice, its docstring says "supplied" and names one other choice that fits the same facts.
4. **Ask if the premise is the answer.** If premise and conclusion give each other, call it a restatement and not a derivation.
5. **No status in Lean comments.** A comment says what a definition is, what a theorem says and what is assumed. It does not say
   how far the work is: no "still open", "not yet", "candidate module", dates, task numbers or retired names. Say "`x` is a premise" and
   not "`x` is still open". Do not drop the premise with the status word. Open work is in TODO.md and SCOPE.md. `tools/comment_check.py` checks this and stale names.
6. **In the md files use these words and no others**: *proved* (no premise is left), *proved given X* (X is a row in SCOPE), *by number*, *supplied*, *open*. "Derived" means proved.
7. **Another reader checks the sentence.** Who wrote a theorem does not sign off what it means. Use `tools/ai_lint.txt` for this.

See [How to solve a system](#how-to-solve-a-system) for the order of work.

**Closing premises.** At the end of a piece of work, look at the rows under "Named premises" in SCOPE.md. A session for this closes premises and adds none.
For each row: derive it, show that it is a cited reading, merge it with another row, or remove what rests on it. The regular upkeep tasks are in `tools/MAP.md`.

## How to solve a system

Most work here is to solve a system: a link, a record, a nucleon, one reading of a triangle. **Work one pillar at a time. Do not try
all six at once.** This has worked again and again: four or five of the six close soon, and what is left is one clear question.

1. **Name the system.** Say what persists, what its states are and what one step does. If two accounts of it are mixed, split them first.
2. **Make a table** of the six pillars: Protocol, Map, Margin, Toll, Governor, Capacity. For each one write what it asks of this system.
3. **Take one pillar.** Hold the others as given. Look first for a theorem that has it already. Prove it, and go to the next.
4. **Start with the easy ones.** Leave the hard one to the end. The others often say what it has to be.
5. **For a pillar that you hold as given**, add a row to SCOPE with "held for now" and what closes it.
6. **At the end say what is left**, in one sentence, as a question about one pillar. Go back through the rows of this system before
   you start the next one.

If the work goes round in circles, look which pillar it is about. If it is about more than one, or always about the same hard one, go
back to step 2. A pillar that will not close often waits on a system one layer below. If a pillar is messy check it if is actually a full system on its own or even a full 3 sub system.
Before you search for a number, list the systems that it rests on. If one of them is not derived, do that one first. If two forms of one
thing are in use (as the triangles and the pulse were for a tick), join them first.

Examples: `E8Action/Link/LinkPillars` (a link), `HadronAction/TotalPillars` (a nucleon), `HadronAction/FieldPillars` (its electric field),
`HadronConstants/ThreeSystems` (a row with three systems), `E8Transitions/Readers` (one reading).

## Where things live

`src/<Library>.lean` imports `src/<Library>/`. The libraries, in order (`src/AuditDependencies.lean` enforces this):

| Group | Libraries | May import |
| --- | --- | --- |
| Foundation | PersistenceMechanics, E8Substrate, E8Action with `E8Action.Machine`, E8Constants, E8Transitions, E8Transfer | Only earlier Foundation libraries |
| Particles | ParticleSubstrate, ParticleAction, ParticleConstants, ParticleTransitions, ParticleTransfer | Foundation and each other. An import against the order is a back-edge: list it in the audit's `backEdges` and in the OVERVIEW. It may read a concept and never redefine it |
| Composites | HadronSubstrate, HadronAction, HadronConstants, HadronTransitions, HadronTransfer, AtomSubstrate, PMAtoms, PMCosmology | Everything earlier, one way |

PersistenceMechanics has no E8 in it. PMAtoms and PMCosmology are parked.

**One canonical definition per concept.** Before you add a definition or a module:

1. Look in the two tables below. If the object is there, use that name.
2. Search for the idea and not only for your word (`grep -rniE "word|synonym" src --include=*.lean`), also in later libraries. Read the header of each hit.
3. A second reading of the same object (another basis or scale) needs a theorem that ties it to the first, next to it. Example: `ForwardTicks.place_is_chart`.
4. If a new definition replaces an old one, delete the old one and its results in the same commit.
5. Name the object and not the idea of the day. Do not reuse a word that has a meaning in "The words" (`src/E8Transitions/OVERVIEW.md`).
6. After a build of the particle libraries run `lake env lean tools/Duplicates.lean`.

### Who owns what

Only where to start. The full list of modules is in the OVERVIEW of each library.

| Concept | Owner | Start with |
| --- | --- | --- |
| Six pillars, persistence, selection. No substrate | PersistenceMechanics | `PillarNecessity`, `UnitaryPillars`, `HeldRecord` (the test of a held record), `FloorSelection`, `DecayChannel` |
| E8 numbers (`D`, `Delta`, `sigma`, `chi`, `nu`), `alpha`, SI units | E8Substrate | `E8Values`, `Impedance` (`causalCoupling`), `SIUnits` |
| Lattice gauge action, execution of records, mass gap | E8Action | `LatticeGibbs`, `Execution/`, `OnePulse`, `ForwardStep`, `MassGap/` |
| Links and light on them, their price and readers | E8Action, `Link/` | `PriceFromReading` (a link), `LineWeight` (a line), `LinkPillars`, `LinkWorld`, `CoupledStep`, `ColourFall` |
| What a tick is, and where its bill comes from | E8Action, `Link/` | `MirrorTick`, `AnyTick`, `OnePulse` |
| The sign of an exchange | E8Action, `Statistics/` | `OwnHops`, `CarrierStatistics` |
| Couplings, VEV, Higgs, gravity, running | E8Constants | `Values` |
| What a node is, and what divides, binds, moves or ends | E8Transitions | its OVERVIEW, "The chain". `ClockStep`, `RootHop`, `SilentLight`, `HeldSpin`, `OpenOrClosed`, `HowFast` |
| Transfer between nodes | E8Transfer | `NodeElimination`, `HeavyLink`, `WallTransfer`, `ReferenceRouting` |
| Root walk, typed modes, colour readout | ParticleSubstrate | `TypedModes`, `ColourMap`, `RecordMotion`, `Timeline`, `Values` |
| Node machine, catalogue, labels, conservation | ParticleAction | `NodeInterface`, `Catalogue`, `MassHop`, `Values` |
| Fermion masses. The only mass definition | ParticleConstants | `RowTemplate.row`, `Values` |
| Decay widths and lifetimes | ParticleTransitions | `MuonDecay`, `Values` |
| Change of generation, mixing | ParticleTransfer | `CKM`, `FlavorCurrent`, `Values` |
| Parts and counts of a composite | HadronSubstrate | `Composite`, `Nucleon`, `Units`, `SpinFlavor` |
| How a composite holds | HadronAction | `TotalPillars`, `HeldNucleon`, `AnyBaryon`, `PairPillars`, `HadronForm`, `FieldPillars`, `VacuumRoom`, `FilledWaves`, `TurnSpeed` |
| Composite masses | HadronConstants | `CompositeMasses`, `ThreeSystems`, `IsospinSteps`, `Values` |
| Hadron decays | HadronTransitions | `NeutronPillars`, `PionCloud`, `OnePlace`, `Values` |
| Transfer between hadrons | HadronTransfer | `NucleonExchange`, `VertexStrength` |
| Nuclei and atoms | AtomSubstrate, PMAtoms | `Nucleus`, `Shells`; `System`, `Hydrogen`, `Values` |
| The sky | PMCosmology, and `Sky/` | `Composition`, `Primordial` |
| Measured values and comparisons | `tools/e8p` | never in `src/` |

The same name with another meaning in another library is a local helper and no rival. Example: `E8Substrate.Channels.channelCapacity = 8` (for a glue class)
and `E8Values.nu = 16`.

### E8 objects and their one name

| Object | Name | Do not make again |
| --- | --- | --- |
| The 22 ticks | `TickSpeeds.ticks` (`TickSpeeds.mem_ticks`) | |
| The six ticks of spacetime | `RestTicks.spacetimeTicks` | lights, six, forward roots |
| The tick that stays in place | `RestTicks.stillTick`. The other one is this less `ClockPlane.cu` | quiet, still, label0 |
| Two opposite ticks | `RestTicks.rest` | clock space |
| The root that no tick touches | `AlignedSectors.q` | |
| Count of ticks | `TickCount.count`, `ClockRing.clockReading` | |
| Reflection in a root | `Splitting.flip gram`. Short name `Volume.mirror`. In the machine files `SubstrateWeylRoots.reflectIn` (`OwnTurn.reflectIn_eq`). On a channel `DarkStep.met` | |
| Place in space | `Space.place`. The same numbers in opposite order are `ClockSymmetry.chart` (`ForwardTicks.place_is_chart`), and half of them `WilsonRoots.displacement` | |
| Links of space | `ClockAlignment.sliceRoots` | messages |
| Step of matter | `ForwardStep`. **The label of a particle (`MassHop.packets`) is not its step** (`MassHop.packet_is_not_step`) | |
| Mass, change of hand | `MassHop.hopRoots`, priced in `RowTemplate.row` | |
| Light, `E`, `B`, the hop of a charge | `E8Transitions.SilentLight`: a phase on each link of the twelve silent hops. With charges and whole numbers: `LinkWorld`. Its direction in the labels: `ParticleAction.GaugeModes`. The older lattice field equations: `MaxwellLattice` | a pair of particles, a record with parts |
| Field of a load, electric or not | `ResponseLaw.lap`. | |
| Speed and clock of a moving record | `RecordMotion` on the lattice, `Redshift` for long waves. They are different functions | |

## Out of scope

The Yang–Mills branch is a test of persistence mechanics and no construction of quantum Yang–Mills. Its classical continuum limit and the finite-volume
setup are in scope. The Clay-level program is not (`src/E8Action/OVERVIEW.md`).
