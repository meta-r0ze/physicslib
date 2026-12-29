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
- The papers were early drafts, this lean is the source of truth and when a formal
  proof find an error the papers will be updated to match the proofs derived here.
- Run `./build.sh` on the appropriate change before finishing.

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
| Generic dynamics, lattice gauge action, mass gap, `beta` | E8Action | `LatticeGibbs`, `GaugePriceScale`, `MassGap/` |
| Execution: records, interfaces, transitions (pillars applied to E8 objects) | E8Action | `Execution/` (`ModeRecord`, `RestProtocol.restRecord`, `MovingRecord.lightRecord`, `CompositeExecution`, `TransitionExecution`) |
| One-tick unitary steps: limits of one hop, twins, the step of the six forward ticks | E8Action | `OneHop`, `TwinSheets`, `ForwardStep`, `StayStep`; with a field `JointStep`; which steps keep a bill `PulseBalance`, `OnePulse` |
| Tree-level Compton scattering Ward identity | E8Action | `Compton` (`comptonAmplitude`, `compton_ward`) |
| The rule of a link, and its six pillars | E8Action | `TickLight` (light, its price and its source), `WholeRate` (whole units of the rate, size of the charge), `LightPrice` (the price from persistence), `ShortestWave` (why the price is below `1/3`), `JointStep` (matter and links in one step), `PortRegister` (what a charge must hold when it hops), `PortCoin` (which unitaries act on the six ways), `FiniteLink` (a link with a top), `UnitStock` (its units as a stock, and the square), `SlotMoves` (what routing can not do), `FieldMoves` (the least change of the field and of a hop), `PortWorld`, `PortPrice`, `PortRecord` (a charge on links with no top, a model), `FiniteWorld` (with a top, a model), `Exchange` (nodes that exchange a step), `Machine.RegisterExchange` (two carriers in one act), `FluxParts` (slope, rounds and even part of the numbers on the links), `LinkRate` (the general rule), `LinkRecord`, `TriangleTime` |
| Which meetings keep the charge; dark steps | ParticleAction | `ChargeMeeting`, `DarkStep` |
| Vacuum constants: couplings, VEV, Higgs, gravity, running | E8Constants | `Values` |
| Transfer between E8 nodes: node elimination, reference routes, wall transfer and phase, transfer rates | E8Transfer | `NodeElimination`, `ReferenceRouting`, `WallTransfer`, `WallHopPhase`, `CertainTransferRate`; modes in PersistenceMechanics `InformationTransfer` |
| Root walk, typed modes, colour readout | ParticleSubstrate | `TypedModes`, `ColourMap`, `RecordMotion`, `Packet`, `RecordWays`, `RelativeClock` (speeds, spread and clock of a moving record), `ElectronAudit`, `Timeline`, `PassReach`, `RootOrder`, `ForwardTicks`, `ClockParts`, `Values` |
| Node machine, records, laws, boundary, flavour transfer | ParticleAction | `NodeInterface`, `NodeBoundary`, `NodeRecord`, `NodeLaws`, `NodeReferenceSelection`, `DensityGrain`, `Transfer.ActiveAddress`, `Transfer.FirstTransfer` |
| Particle catalogue, labels, conservation, thresholds | ParticleAction | `Catalogue`, `CatalogueSelection`, `Values` |
| Fermion masses (Tier Ladder rows) | ParticleConstants | `RowTemplate.row`, `Values` (`muon`, `tau`, quark ratios). The only mass definition. |
| Decay widths and lifetimes, decay transitions | ParticleTransitions | `Values`, `MuonDecay`, `MuonTransition` |
| Generation change, CKM/mixing | ParticleTransfer | `CKM`, `FlavorCurrent`, `Values` |
| Composites, counts and per-line hadron constants | HadronSubstrate | `Composite`, `Nucleon`, `Occupancy`, `CausalCone`, `Units` (`line`, `upkeep`, `strangeStep`, `inverseD`), `AxialCount`, `EqualParts` (the quarks of a nucleon read alike), `SpinFlavor`, `SingletReference`, `TollGovernor`, `StrangeCarrier`, `ChannelShares` |
| The composite's execution: switches and hold, closed hold, nucleon interface, event passages | HadronAction | `HadronForm`, `ClosedHold`, `NucleonInterface`, `HeldNucleon` (the nucleon as one held record), `EventPassages` |
| Composite masses and spectrum | HadronConstants | `CompositeMasses`, `HadronTemplate`, `NucleonLedger`, `SpinFlip`, `StrongDressing`, `Values` |
| Hadron decays (species ledger, channel class, neutron, pion, kaon widths and lifetimes) | HadronTransitions | `Particle.mass`, `ChannelClass`, `OpenChannel` (the neutron with its way out in the update), `NeutronRate` (its law and rate from the pulse), `NeutronLight` (the light that goes off with it), `NeutronContinuum`, `ChargedCurrentRate`, `Values` |
| Transfer between hadrons | HadronTransfer | `NucleonExchange` (crossing and range), `PionSpin` (spin and label factors) |
| Nuclear and atomic structure | AtomSubstrate | `Nucleus`, `Labels`, `ElectronCloud`, `Shells`, `PairCounts`, `NuclearGraph`, `NuclearPacking`, `NuclearTopology` |
| Atomic models and system ladder | PMAtoms | `System`, `SystemTower`, `Values`, `Hydrogen` (readouts), `HeldHydrogen` (radial spectrum) |
| What a node is, and what divides, binds or ends | E8Transitions | `Division`, `JointEnds`, `OneToTwo`, `PairRecords`, `FullTurn`, `WholeTurnSlip`, `ClockStep` (what the clock asks of a step), `SilentLight` (light on the twelve silent roots), `RootHop` (the step of matter on them), `SilentPair`, `LightMatter`, `PulseShare`, `LinkLadder`, `MovingLight`, `SilentReturn`, `OpenRoom` (light to a pair, and if it comes back), `MixedStep` (forward hops beside the common tick), `WhichHop`, `OwnCount`, `EvenCount` (which hops are left), `Reach` (how far a pulse goes), `RoundLight`, `OneWave`, `LightSpeed` (the speed of light), `ManyLinks` (how much light a wave holds), `OutForGood` (the pair leaves while the pulse goes on), `FallInStep` (bright waves feed dim ones), `Brightest`, `RareBright` (light does not run away), `InSpace` (the pair leaves in three directions), `StaysTogether`, `BoundPair`, `WidePair`, `FieldOfOne` (when two do not part, the state, and the field that holds them), `OneNumber`, `TwoStrengths` (the strength of the links, and the impedance; the total is `E8Action.LinkWorld`), `SecondOrder` (light to a pair, from one unit on a link), `LinkPair` (that coupling in the moving world), `OpenOrClosed` (a state is held if its way out is closed), `HowFast` (the law of decay from the pulse), `PulledWave` (a wave at a charge that pulls it), `SuddenLight` (the light of a charge that starts to move), `MovingLights`, `HeavyLight`, `LoadedHop`, `ShareLaw` (what a load does, and the field law at a site), `Birth`, `Reproduction`, `SplitRecord`, `PairBirth`. The node: `E8Action.Execution.RestProtocol.restRecord`; its price `NodeBill`; two entangled ones `JointRest`; one at a place `E8Action.Circulation`; the test `PersistenceMechanics.HeldRecord`; which way an exchange goes `PersistenceMechanics.Direction`; `PersistenceMechanics.Upkeep`, `JointParts` |
| Growth of the substrate: expansion law, `Λ`, dilution, shares and eras, storage | E8Transitions | `Growth`, `Alike`, `Continuity`, `Waves`, `Region`, `Smallest`, `Differences`, `Fill`, `Stretch`, `Split`, `SplitRecord`, `TickCount`, `TickRecord`, `RestTicks`, `Relative`, `Meeting`, `Spread`, `Birth`, `Volume`, `Reproduction`, `Seed`, `Still`, `Quadratic`, `Release`, `Opening`, `OwnRoute`, `CoherentOpening`, `ClosedStart`, `OwnTurn`, `Observer`, `Ceiling`, `Horizon` (why no field at rest pushes), `EvenSky` (what pushes an even sky), `OneShare`, `FreeShare`, `RestAndInertia`, `LoadResponse`, `OwnScale`, `OneMeasure`, `ClockAndLength` (the stretch as one number, and the links of a loaded place), `Flow`, `OneLaw`, `Pull`, `Neighbours`, `LinkShift`, `PortRoots` (one charge and its links in a closed world) (what the numbers on the links cost and who pays) (which record of a charge and its links lasts), `KeptStep`, `CellReadings`, `WaysToGrow` (all the ways, start here), `RestScale`, `PairBirth` (how a new record is made), `NewNodes`, `QuietNode`, `AllAxes`, `MovingPull`, `Space`, `TwoAccounts`, `Redshift`, `TickSpeeds`, `StepCharge` |
| What fills the universe: dark count, equality, baryon excess | PMCosmology | `Composition`, `Primordial` |
| What an observer sees of the sky, and the test against data (parked) | PMCosmology | `LoadCurve`, `Brightness`, `LoadedLight`, `Ruler`, `SeenByAtoms`, `OnePlace`, `Shares` |
| Links and light on them: the number on a link, its price, its six pillars | E8Action, folder `Link/` (names stay `E8Action.X`) | `LinkPillars` (start here), `LinkWorld`, `OnePulse`, `WholeRate`, `FieldMoves`. The older step in ordered parts: `LinkRate`, `TickLight`, `LightPrice`, `ShortestWave`, `JointStep`, `Port…` |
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
| Light, `E`, `B`, the hop of a charge | `TickLight`: a phase and a rate on each link along an axis. In whole units: `WholeRate`. Its direction in the labels: `ParticleAction.GaugeModes`. The older lattice field equations: `MaxwellLattice` | a pair of particles, a record with parts |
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
