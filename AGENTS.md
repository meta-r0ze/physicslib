# AGENTS.md

## What this repo is

Lean 4 formalization of **Persistence Mechanics** applied to the vacuum. It
contains the paper-series libraries, their audits, and the `e8p` value tool.

The Lean source is the ground truth. The prose docs (`README.md`,
`src/*/OVERVIEW.md`, `src/*/TODO.md`, `tools/e8p/README`) are maps;
when they disagree with a theorem, the theorem wins.

Any new proofs are finding the values of the E8 substrate and *then* comparing it to
SM values. The tools/e8p contains experimental values.

When creating new proofs they should either prove out something on top of existing proofs
or show that something persists.  See the PersistenceMechanics.lean

The git repositories of the papers might be helpful if cloned for explaining more of the logic
behind the proofs.

## Layout

```text
src/PersistenceMechanics.lean + src/PersistenceMechanics/
src/E8Substrate.lean         + src/E8Substrate/
src/E8Action.lean            + src/E8Action/
src/E8Constants.lean         + src/E8Constants/
src/E8Transitions.lean       + src/E8Transitions/
src/E8Transfer.lean          + src/E8Transfer/
src/ParticleSubstrate.lean         + src/ParticleSubstrate/
src/ParticleAction.lean + src/ParticleAction/
src/ParticleConstants.lean  + src/ParticleConstants/
src/ParticleTransfer.lean            + src/ParticleTransfer/
src/ParticleTransitions.lean + src/ParticleTransitions/
src/HadronSubstrate.lean       + src/HadronSubstrate/
src/HadronAction.lean          + src/HadronAction/
src/HadronConstants.lean       + src/HadronConstants/
src/HadronTransitions.lean     + src/HadronTransitions/
src/HadronTransfer.lean        + src/HadronTransfer/
src/AtomSubstrate.lean       + src/AtomSubstrate/
src/PMAtoms.lean             + src/PMAtoms/
src/PMCosmology.lean         + src/PMCosmology/

src/classification/          vendored class-number-one proof (Apache-2.0)
tools/e8p/                   E8-Persistence value CLI + reporter tests
src/AuditStrict.lean         standard-axiom audit
src/AuditDependencies.lean   paper import-boundary audit
```

Each paper library has its own `README.md`, `OVERVIEW.md` and
`TODO.md`. Read those before changing a module.

## Build and check

```sh
./build.sh                # build everything, run audits, run e8p checks
./build.sh build          # build only
./build.sh audit          # axiom + dependency audits only
./build.sh e8p            # build e8p + formatter/reporter checks
./build.sh E8Action       # one library
./build.sh src/E8Action/LatticeSiteAction.lean   # one file (OLean)
```

Fast inner loop while editing one proof. `lean` typechecks *without* writing
OLeans, so it is the quick "is my edit correct?" check; reach for `fast` only
when you actually need the compiled artifact:

```sh
./build.sh lean PMAtoms.TwoLedger   # typecheck one module (no OLean)
./build.sh lean                     # typecheck your changed/untracked .lean files
./build.sh lean PMAtoms             # typecheck a whole library (slower, one file at a time)
./build.sh fast PMAtoms.TwoLedger   # now actually build the OLean
./build.sh check src/PMAtoms/TwoLedger.lean
./build.sh watch src/PMAtoms/TwoLedger.lean
LEAN_JOBS=8 ./build.sh lean src/PMAtoms/TwoLedger.lean
```

`fast` builds only OLean artifacts (no C/ilean); `FAST_OLD=1` additionally
skips transitive dependency checks when imports are unchanged.
Heavy certificates with no importers belong in `PMChecks`; `fast`, `build`, and
the default target skip it, `full` builds it.

Under the hood this is one Lake package with one `.lake` cache. The e8p binary is
`.lake/build/bin/e8p`.

## Ground rules

- No `sorry`, `admit`, `axiom`, or `native_decide` in shipped proofs. Use
  `decide +kernel`.
- Shipped declarations may depend only on `propext`, `Classical.choice`, and
  `Quot.sound`. `src/AuditStrict.lean` enforces this.
- Preserve the paper dependency direction. `src/AuditDependencies.lean` rejects
  a paper importing a later paper.
- Do not edit `src/classification/` except for its license/provenance files; it
  is vendored Apache-2.0 code with its own `Audit.lean`.
- Do not put measured constants into theorem statements. Measured references
  belong in `tools/e8p/E8PConstants/Experimental.lean` or the falsifiable
  prediction ledger.
- When adding or changing a theorem, update the relevant `OVERVIEW.md` and
  `TODO.md`.
- `python3 tools/comment_check.py` runs before each `./build.sh`. `tools/Premises.lean` and `tools/gov.py` run in `./build.sh audit`.
- After moving or renaming a theorem run `python3 tools/readme_links.py`. It corrects the links to Lean files in the top `README.md`
  and in the E8Transitions overview, and names the ones it can not find.
- The papers were early drafts, this lean is the source of truth and when a formal
  proof find an error the papers will be updated to match the proofs derived here.
- Run `./build.sh` on the appropriate change before finishing.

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

**Gov session.** This closes named premises and adds none. `python3 tools/gov.py` says if one is due: at the end of a piece of work, or if
the rows in SCOPE went up by 30 since the last one. Take the area that the next work reads, and first the rows that most results use.
For each row: derive it, show that it is a cited reading, merge it with another row, or remove what rests on it. At the end run `python3 tools/gov.py --mark`.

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
back to step 2. A pillar that will not close often waits on a system one layer below.

Examples: `E8Action/Link/LinkPillars` (a link), `HadronAction/TotalPillars` (a nucleon), `HadronAction/FieldPillars` (its electric field), `HadronAction/PriceOut` (what the price of a link decides), `HadronAction/VacuumRoom` (a whole and its vacuum), `HadronConstants/ThreeSystems` (a row with three systems), `E8Transitions/Readers` (one reading).

## Where things live

One canonical definition per concept. Search the owning library first; other libraries read it.

**Before you add a definition or a module:**

1. Look for the object in the table "E8 objects and their one name" below. If it is there, use that name.
2. Search the repo for the idea and not only for your word for it (`grep -rniE "word|synonym" src --include=*.lean`). Read the header of each hit, also in later libraries.
3. If you need a second reading of the same object (another basis, another scale), prove the theorem that ties it to the canonical one, next to it. Example: `ForwardTicks.place_is_chart`.
4. If a new definition replaces an old one, delete the old one and its results in the same commit.
5. Name the object and not the idea of the day. Do not reuse a word that has a meaning in "The words" (`src/E8Transitions/OVERVIEW.md`).
6. After a build of the particle libraries, run `lake env lean tools/Duplicates.lean`. It lists definitions with the same E8 value and theorems with the same statement.

Three groups (`src/AuditDependencies.lean` enforces them):

| Group | Libraries, in default order | May import |
| --- | --- | --- |
| Foundation | PersistenceMechanics, E8Substrate, E8Action with `E8Action.Machine`, E8Constants, E8Transitions, E8Transfer | Only earlier Foundation libraries |
| Particles | the rest of ParticleSubstrate (transport), ParticleAction, ParticleConstants, ParticleTransitions, ParticleTransfer | Foundation and each other. An import against the default order is a back-edge: list it in the audit's `backEdges` and in the importing library's OVERVIEW |
| Composites | HadronSubstrate, HadronAction, HadronConstants, HadronTransitions, HadronTransfer, AtomSubstrate, PMAtoms, PMCosmology | Everything earlier, one way |

A fast static check of this order at library level: `python3 tools/library_level_check.py` (expect
`upward edges: 0`). The Lean audit is `src/AuditDependencies.lean`.

A record's mass and its lifetime are readings of one system, so the Particles libraries may read
each other. One canonical definition still holds: a back-edge reads a concept, it never redefines it.

| Concept | Owner | Canonical names |
| --- | --- | --- |
| Six pillars, persistence, selection, floors (substrate-free) | PersistenceMechanics | `PillarNecessity` (`Model`, `Persists`), `UnitaryPillars`, `StationaryNecessity`, `FloorSelection`, `DecayChannel`, `Capture`, `CoherentRecord` and `RecordBounds` (when an amplitude lasts), `TimeDirection` (entropy and which way time goes), `KeptMove` (a step that is done only if a reading stays), `Population` (how many records a closed world holds) |
| Paper III interface rules (substrate-free) | PersistenceMechanics | `CapacityPartitioning`, `ReversibleEncoding`, `ImpedanceMatching` |
| E8 numbers (`D`, `Delta`, `sigma`, `chi`, `nu`), `alpha` | E8Substrate | `E8Values`, `causalCoupling` (`Impedance`) |
| SI units, electron mass in eV/MeV/GeV/u | E8Substrate | `SIUnits` (exports: `E8Constants.Values.electronGeV`, PMAtoms `Hydrogen.electronMassEV`) |
| Generic dynamics, lattice gauge action, mass gap, `beta` | E8Action | `LatticeGibbs`, `GaugePriceScale`, `LoopReading` (a triangle is read once), `CoupledStep` (all links over one step of the clock, weak waves), `OddBlock` (which rounds of steps are steps again), `Grouped` (the readers when links are put together), `ColourLine` (the price of a line of colour), `ReturnFlag`, `TickTransfer` (the step of a link over a tick), `TickReading` (what a tick can read of a rate), `ColourPrice` (a link with colour over a hop), `MassGap/` |
| Execution: records, interfaces, transitions (pillars applied to E8 objects) | E8Action | `Execution/` (`ModeRecord`, `RestProtocol.restRecord`, `MovingRecord.lightRecord`, `CompositeExecution`, `TransitionExecution`) |
| One-tick unitary steps: limits of one hop, twins, the step of the six forward ticks | E8Action | `OneHop`, `TwinSheets`, `ForwardStep`, `StayStep`; which steps keep a bill `OnePulse` |
| Tree-level Compton scattering Ward identity | E8Action | `Compton` (`comptonAmplitude`, `compton_ward`) |
| What a link can do, and nodes that exchange a step | E8Action | `SlotMoves` (what routing can not do), `FieldMoves` (the least change of the field and of a hop), `Exchange`, `Machine.RegisterExchange` (two carriers in one act), `TriangleTime` |
| Which meetings keep the charge; dark steps | ParticleAction | `ChargeMeeting`, `DarkStep` |
| Vacuum constants: couplings, VEV, Higgs, gravity, running | E8Constants | `Values` |
| Transfer between E8 nodes: node elimination, reference routes, wall transfer and phase, transfer rates | E8Transfer | `NodeElimination`, `HeavyLink` (a link that costs far more than what it carries), `ReferenceNode`, `ReferenceNodeBoundary`, `ReferenceRouting`, `ReferenceClassHop`, `CarrierAdmittance`, `WallTransfer`, `WallHopPhase`, `CertainTransferRate`; modes in PersistenceMechanics `InformationTransfer` |
| Root walk, typed modes, colour readout | ParticleSubstrate | `TypedModes`, `ColourMap`, `RecordMotion`, `Packet`, `RecordWays`, `RelativeClock` (speeds, spread and clock of a moving record), `ElectronAudit`, `Timeline`, `PassReach`, `RootOrder`, `ForwardTicks`, `ClockParts`, `Values` |
| Node machine, records, laws, boundary, flavour transfer | ParticleAction | `NodeInterface`, `NodeBoundary`, `NodeRecord`, `NodeLaws`, `NodeReferenceSelection`, `DensityGrain`, `Transfer.ActiveAddress`, `Transfer.FirstTransfer` |
| Particle catalogue, labels, conservation, thresholds | ParticleAction | `Catalogue`, `CatalogueSelection`, `Values` |
| Fermion masses (Tier Ladder rows) | ParticleConstants | `RowTemplate.row`, `Values` (`muon`, `tau`, quark ratios). The only mass definition. |
| Decay widths and lifetimes, decay transitions | ParticleTransitions | `Values`, `MuonDecay`, `MuonTransition` |
| Generation change, CKM/mixing | ParticleTransfer | `CKM`, `FlavorCurrent`, `Values` |
| Composites, counts and per-line hadron constants | HadronSubstrate | `Composite`, `Nucleon`, `Occupancy`, `CausalCone`, `Units` (`line`, `upkeep`, `strangeStep`, `inverseD`), `AxialCount`, `ColourNames` (colour names the parts of a nucleon), `EqualParts` (the quarks of a nucleon read alike), `SpinFlavor`, `SingletReference`, `TollGovernor`, `StrangeCarrier`, `ChannelShares` |
| The composite's execution: switches and hold, closed hold, nucleon interface, event passages | HadronAction | `HadronForm`, `ClosedHold`, `NucleonInterface`, `HeldNucleon` (the nucleon as one held record), `SpinRate`, `ColourSpin`, `CommonRate`, `Orbit`, `Together` and `ReturnRate` (the terms of its total), `SpinRoom` (how much the hop can give), `TotalPillars` (its six pillars), `AxialRoom`, `ProtonNeutron` (which terms tell the two apart), `EventPassages` |
| Composite masses and spectrum | HadronConstants | `CompositeMasses`, `HadronTemplate`, `NucleonLedger`, `ThreeSystems` (the row by systems and pillars), `IsospinSteps` (d for u in a whole), `StrangeCost` (one s in mesons and baryons), `SpinFlip`, `StrongDressing`, `Values` |
| Hadron decays (species ledger, channel class, neutron, pion, kaon widths and lifetimes) | HadronTransitions | `Particle.mass`, `ChannelClass`, `OpenChannel` (the neutron with its way out in the update), `NeutronRate` (its law and rate from the pulse), `NeutronLight` (the light that goes off with it), `NeutronPillars` (its six pillars), `NeutronContinuum`, `ChargedCurrentRate`, `Values` |
| Transfer between hadrons | HadronTransfer | `NucleonExchange` (crossing and range), `PionSpin` (spin and label factors), `OverlapSlots`, `OnePlace`, `SlotOverlap`, `Contact`, `JointCover`, `OneWhole` and `SpinFloor` (two nucleons at one place) |
| Nuclear and atomic structure | AtomSubstrate | `Nucleus`, `Labels`, `ElectronCloud`, `Shells`, `PairCounts`, `NuclearGraph`, `NuclearPacking`, `NuclearTopology` |
| Atomic models and system ladder | PMAtoms | `System`, `SystemTower`, `Values`, `Hydrogen` (readouts), `HeldHydrogen` (radial spectrum) |
| What a node is, and what divides, binds or ends | E8Transitions | `Division`, `JointEnds`, `OneToTwo`, `Filling` (which waves are taken), `ClockStep` (what the clock asks of a step), `SilentLight` (light on the twelve silent roots), `RootHop` (the step of matter on them), `SilentPair`, `SpinWrite` (what a hop writes with its spin), `NoTwist` (the plane of light does not turn), `Pace` (links that light goes over in a tick), `Readers` (what reads a triangle, and the strength of a link), `ChannelReaders` (the channels of E8 as the readers), `HeldSpin` (the spin that a moving record keeps), `FilledHold` (what the filled lower waves do to it), `WallTurn` (how a pair with no colour is felt), `SpinShare` (what of a hop sees the spin), `OneWay` (records through a way in a tick), `LightMatter`, `PulseShare`, `LinkLadder`, `MovingLight`, `SilentReturn`, `OpenRoom` (light to a pair, and if it comes back), `MixedStep` (forward hops beside the common tick), `WhichHop`, `OwnCount`, `EvenCount` (which hops are left), `Reach` (how far a pulse goes), `RoundLight`, `OneWave`, `LightSpeed` (the speed of light), `ManyLinks` (how much light a wave holds), `OutForGood` (the pair leaves while the pulse goes on), `FallInStep` (bright waves feed dim ones), `Brightest`, `RareBright` (light does not run away), `InSpace` (the pair leaves in three directions), `StaysTogether`, `BoundPair`, `WidePair`, `FieldOfOne` (when two do not part, the state, and the field that holds them), `OneNumber`, `TwoStrengths` (the strength of the links, and the impedance; the total is `E8Action.LinkWorld`), `SecondOrder` (light to a pair, from one unit on a link), `LinkPair` (that coupling in the moving world), `Emission` (one charge gives off one wave of light), `Write` (what a hop writes on its link), `Current` (the pull of a charge on light is its group speed), `Following` (the field that goes with a charge), `OpenOrClosed` (a state is held if its way out is closed), `HowFast` (the law of decay from the pulse), `PulledWave` (a wave at a charge that pulls it), `SuddenLight` (the light of a charge that starts to move), `UnitPull` (how hard it pulls, from the bill of a link), `MovingLights`, `HeavyLight`, `LoadedSite` (what a load does to a site), `Birth`, `Reproduction`, `SplitRecord`. The node: `E8Action.Execution.RestProtocol.restRecord`; its price `NodeBill`; two entangled ones `JointRest`; one at a place `E8Action.Circulation`; the test `PersistenceMechanics.HeldRecord`; which way an exchange goes `PersistenceMechanics.Direction`; `PersistenceMechanics.Upkeep`, `JointParts` |
| Ticks, steps, seeds and splits, and what an event keeps | E8Transitions | `TickCount`, `TickRecord`, `RestTicks`, `TickSpeeds`, `StepCharge`, `Space`, `Relative`, `Meeting`, `Redshift` (the clock and the shift of a record), `Split`, `Spread`, `Volume`, `Seed`, `Still`, `Release`, `Opening`, `OwnRoute`, `PortRoots`, `QuietNode`, `AllAxes`, `KeptStep`, `RestAndInertia` |
| What fills the universe: dark count, equality, baryon excess | PMCosmology | `Composition`, `Primordial` |
| The sky, parked: how things get apart, what pushes, what an observer sees, the test against data | PMCosmology, folder `Sky/` (names stay `PMCosmology.X`) | `Growth`, `Alike`, `Continuity`, `Waves`, `Region`, `Smallest`, `Differences`, `Fill`, `Stretch`, `TwoAccounts`, `Quadratic`, `Observer`, `Ceiling`, `Horizon`, `EvenSky`, `Flow`, `OneLaw`, `Pull`, `Neighbours`, `WaysToGrow`, `RestScale`, `NewNodes`, `MovingPull`, `ClosedStart`, `CoherentOpening`, `OwnTurn`, `KeptRate`, `LoadCurve`, `Brightness`, `LoadedLight`, `Ruler`, `SeenByAtoms`, `OnePlace`, `Shares` |
| The sign of an exchange, and two carriers in one bank | E8Action, folder `Statistics/` (names stay `E8Action.X`), and `CarrierStatistics` | `OwnHops` (start here), `SpokeRead` (the test of the three rules), `DoubleHop`, `SameOperation`, `WholeBank`, `BankRepair`, `BankBill`, `RootMeet`, `SlotExchange`, `MeetingSites`, `ExchangeLinks` |
| Links and light on them: the number on a link, its price, its six pillars | E8Action, folder `Link/` (names stay `E8Action.X`) | `LinkPillars` (start here), `LinkWorld`, `OnePulse`, `FieldMoves`, `SlotMoves`; the names of the six ways `SixWays`. |
| Experimental values and comparisons | `tools/e8p` | never in `src/` |

Names reused with a different meaning in another library are local helpers, not competing
definitions. Examples: `E8Substrate.Channels.channelCapacity = 8` (per glue class) vs
`E8Values.nu = 16`; `E8Constants.Partition.strongCoupling` (the coupling formula) vs ParticleAction
`CarrierAmplitude.strongCharge` (`g_s`).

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

## Finding things

- `source ~/.elan/env` if `lake` is not on `PATH`.
- `rg "theorem .*yang" src/E8Action`
- `#check E8Action.LatticeSiteAction.d4_yang_mills_action`
- `#print axioms ...`
- `lake env lean src/E8Action/Foo.lean`

## Scope reminder

The Yang–Mills branch is a test of persistence mechanics, not a construction of
quantum Yang–Mills. Its classical continuum limit and finite-volume Euclidean
setup are in scope; the Clay-level quantum program is not. See
`src/E8Action/OVERVIEW.md` and `src/E8Action/TODO.md`.
