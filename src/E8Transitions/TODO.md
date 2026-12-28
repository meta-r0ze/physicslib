# E8Transitions — open work

The chain is in the [README](README.md), and what was tried in the [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in [SCOPE](../../SCOPE.md#named-premises). Data comes in once, at the end, and may not choose between readings.

## Records: close the chain

In this order.

1. **Does the matter of the constants keep the clock?** `ParticleSubstrate.WilsonRoots` has forward, backward and silent roots in one total, with the rates `1/12`, `1/12` and `√2/12` (`FixedWalk.fixedRates`). Such a total does not keep the clock reading, and `RootHop.matter_step` has the silent roots alone. Say if the first is the second read for many ticks, or if they are two steps. This is first since both can not be the step of E8.
2. **Follow the pair event.** Construct the joint light and matter generator giving the vertices of `SilentPair`. Track how the light loses the phase that the pair gains.
3. **Does E8 take the silent step?** The clock allows it. Look for what excludes the forward hop from PM, and not from a vacuum that lasts by number.
4. **Do the prices of the links act in the same pulse?** For the reflections no order is fair (`ClockStep.only_idle`). In order and with small turns a whole-turn slip is rare and not gone.
5. **Why has light the speed of matter?** By number it has to, for light matter. One price for light and matter together would say why. Then the mass is left.
6. **Join the event and the parting.** `SilentPair` makes a pair at rest. `OpenRoom.parts` needs one that moves. Take light with more than the least cost, so that the two leave with `q` and `−q`, and use the amplitude as the packet. Then in three directions.
7. **Does a wave of light that is there favour itself?** A pair that ends gives light. Is the share into a wave that has `n` of light already larger by `n + 1`? This is the usual way for light to come in step, and it needs no settling and no loss. It needs light that is counted, which is in the joint generator of 2.

**Smaller:**

* What the three waves of light that do not go to rest go over to.
* A bound for what gets past one hop in a tick. The top on the spread of the distances rests on one hop for each tick (`Space.one_hop`), so with silent hops it needs this bound.
* Very fast charges give off light until they are slower. Say if PM allows this. The record is still there.
* More than one carrier and two waves of light, and past second order.

## Records: binding, decay and the test

1. **Binding.** A saving needs a term in the update that acts on both, since entanglement alone gives none (`JointParts.bill_adds`). `PersistenceMechanics.Execution.CompositeExecution` holds one state for each part, so an entangled whole has to be read as in `JointRest.view`.
2. **Decay.** The way back of a pair is there (`PairRecords.goes_down`). Say what the fresh room is on E8 in which a decay does not come back (`Region.fixed_no_decay`).
3. **Use the test of a held record.** `PersistenceMechanics.HeldRecord.Held` reads the state and the update alone. In these modules a record is an argument and is not built: `HadronAction.NucleonInterface`, `HadronTransitions` (`PionTransition`, `KaonTransition`, `NeutronTransition`), `HadronConstants.MesonLines`, `ParticleTransitions.MuonTransition`, `PMAtoms` (`NucleusInterface`, `AtomInterface`, `HydrogenInterface`).
4. **Coupling, or unequal drives?** The test asks for a coupling, so a pair at rest can pass (`PairRecords.rest_same_drive`). Say which of the two PM asks for.

**Waits for the choice of the step** (3 above). These belong to the six ways with forward hops (`E8Action.PortCoin`): if its flows are something else than matter that is seen (`E8Action.Circulation.square_iff`, `tools/two_loops.py`), and what a kick does after the first tick (`Circulation.leak`).

**A lead from cellular automata.** Reversible rules on changing networks do not make a node without help. Either new names are parts of the old name, or each node has a hidden store of blank nodes (Arrighi, Durbec, Emmanuel, arXiv 1805.10330). For E8 the lower waves are such a store (`PairRecords.goes_up`). It holds carriers and no phase.

## Distances

**The growth of the distances does not fit the sky** ([Against the data](OVERVIEW.md#against-the-data)). So one of its premises is wrong, or light in the sky does not follow the metric of own clocks. In the order in which they depend on each other:

1. **Light on the links with a load.** `LoadedLight` takes the metric of own clocks for light. Derive it from the links: the speed of light on a loaded refresh (`LightShare.block_speed`), for free light. This is one of the two things that the misfit leaves.
2. **The premise of the field law.** `Horizon` and `MovingPull` use the law at each site with one `Λ`. The misfit says that this or 1 is wrong. Say which, from the capacity of a site and not from the sky.
3. **A finite top on the cost at an address.** It closes the list of the ways to grow (`WaysToGrow.with_top`). The cells of the native machine have finite alphabets, so there it holds. For links it waits for E8Action.
4. **An event of heavy records that reads its place in the refresh** (`KeptStep.kept_slot`). Exclude it, or say what it does to the kept steps.

**Not needed for this:** which single nodes meet, and at what reach (`Meeting.fuse_iff`). What sets the size of the first differences, and whether the clock stops at the smallest state (`Smallest.stopped_turn`).
