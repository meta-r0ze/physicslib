# E8Transitions — overview

This page says what was asked, what the answer is, and how firm it is. The header of each module has its full list of results.

| Status | Meaning |
| --- | --- |
| **Settled** | Proved, on E8 or on PM alone |
| **On a premise** | Proved, if the named premise holds. The premises are at the end |
| **Ruled out** | Tried, and shown not to work |
| **Set aside** | Correct, but another result does the job |
| **Open** | In [TODO](TODO.md) |

## Three layers

| Layer | What it is | Does it change? |
| --- | --- | --- |
| Addresses | E8, the pattern of the differences | No. It is fixed |
| Nodes | What is at an address and takes a step at each tick | A node keeps its step until it meets another. The distance between two nodes changes if their steps differ in space |
| Records | Waves and groups on top of the nodes. Mass is here | Yes, smoothly. They drift at a mean speed |

## What a transition is

**Four counts, and none gives the next** (`Division`).

| | What it is | Can its number change in a closed world? |
| --- | --- | --- |
| Occupied cells | Full carrier labels | No (`E8Action.NativeCarrierState.occupation_preserved`) |
| Occupied sites | Sites with a full cell | Yes, up to the number of cells (`Division.sites_le_cells`, `E8Action.SiteSeparation.separates`) |
| Separate records | Readings that follow their own rule and do not limit each other | No, if nothing is lost (`PersistenceMechanics.Population.same_number`). At most `2ᵏ ≤ C(8V, N)` for `N` full cells on `V` sites (`Division.records_room`) |
| Persisting nodes | Occupied carriers whose every possible state turns at one rate under the update of its own site, with a pair that this update couples (`PersistenceMechanics.JointParts.Held`, `E8Action.Execution.JointRest`) | **Open.** `AdmittedExecution` alone does not ask for this and fits each update, also an empty one (`Division.definition_counts_nothing`) |

**The node.** The one that is worked out is `E8Action.Execution.RestProtocol.restRecord`:

| What | Its owner |
| --- | --- |
| What occupies it | An amplitude on the two walls of one site |
| What makes it one record | It is one state that only turns its phase |
| Capacity | One line, `π` of phase for each tick |
| Margin | The cell of its site |
| Map | The phase, held to a reference |
| Protocol | One component of each wall, coupled by the hop. Without the hop it fails (`restProtocol_needs_hop`) |
| Governor | The norm, which the update keeps |
| Toll | One tick |
| What makes two of them two | Two occupied carriers, each held by its own site. The bill shows it: `2 √(d² + 1)` and not `√(d² + 1)` (`JointRest.joint_bill`, `spread_bill`). They may be entangled (`singlet_two_nodes`) |
| When it ends | A pillar fails. In a closed finite world it then comes back (`Region.fixed_no_decay`, `PersistenceMechanics.DecayRoom.finite_no_law`) |

**What a node costs** (`E8Action.Execution.NodeBill`, `PersistenceMechanics.Upkeep`). Three objects, and only the last has the price `Z = α⁻¹`.

| Object | Demand for one refresh | Lasts? |
| --- | --- | --- |
| Vacuum node with its background | `0` above the background. The total is not derived: a common rate does not show (`zero_is_relative`) | Yes. It owes Capacity and Toll only |
| Rest record that a vacuum node carries | `√(d² + 1)` | Yes, up to `43 π` on one line |
| Minimal defect of the six-term sum | `Z`, on PM-1's reading | Not built as a state |

| Quantity | Value | What it is |
| --- | --- | --- |
| `Δ` | `43` | Length of one refresh in ticks |
| `N` | `32` | Channels at a node: how many values, not how much work |
| `M = Δ − N` | `11` | Ticks of a refresh that are over the channels: a count of slots |
| `πΔ` | `135.1` | Capacity of one line for one refresh: the most phase that can be told apart |
| `Z` | `137.04` | Expected transitions of a minimal defect for one refresh: impedance |
| `α` | `1/Z` | The admittance. A probability on PM-1's reading |
| One event | `1` | One radian of rest phase for one refresh: a unit, by convention |

* **A turn of the clock gives room and no work.** What is not used is gone. A reserve that adds up reads the count of ticks (`reserve_is_clock`). On finitely many states there is none (`Upkeep.finite_saturated`).
* **The threshold is `demand ≤ intake` at each tick** (`Upkeep.regimes`), and not `Z`. A record falls below it if its phase for each tick is more than its lines hold.
* **Upkeep is no fuel.** In a closed world a bill that uses up a stock is not paid for good (`Upkeep.closed_bill`).
* **What two nodes can pass on** is what the update keeps: carriers, and phase rate through a term that acts on both. Room can not be passed on, and phase itself is no stock.

**Entangled records** (`JointEnds`, `E8Action.Execution.JointRest`). Two carriers can be entangled and each a whole record, each held by its own two walls. The common state costs nothing and saves nothing. That they are at two places is a premise: the rest update has no hop in space.

**No free record stays at a place** (`OneToTwo.walk_not_at_a_place`, `wall_not_at_a_place`). A state at one place has all momenta, and the rate depends on the momentum. So a record that lasts is a wave on all places. The position in the reading of the rest record is put in and not read (`place_is_given`). It needs something that holds it.

**On the ways of a node there is one: a closed flow** (`E8Action.Circulation.square_held`). A carrier that goes around a square is on four places, turns at the rest phase `μ` and does not spread. It is not bound, since a free wave at rest has the same rate. It does not move, and flux through the square ends it. It stands on the premises of `PortCoin`, and the phases on the links are given. It is no current (`no_current`), and no given field takes a rate below `μ` (`rate_floor`). By number its own light lets it spread in some `300` ticks. **Two of opposite charge bind** by number: they stay within one hop of each other and move as a whole (`tools/two_loops.py`). But flows need a unitary with `e = o` (`square_iff`), and matter that is seen can not have it: the carrier or its opposite would fall into a flow near a charge.

**Held or moving, and not both** (`PersistenceMechanics.HeldRecord`). A state with one rate has the same weight at each place for all time. So for a record that can move, what is held is the relation of its parts. For the rest record these are the two walls.

**Does the clock pay for records?** (`FullTurn`, `WholeTurnSlip`) A tick keeps the phase only up to `2π`. An event that gains one whole turn is a **whole-turn slip**. The three requirements allow it (`requirements_allow`). Each event has a mirror that is a slip with the same amplitude, since a carrier hops at each tick (`mirror`). So waves of matter would use it with two waves of light and not with one (`one_light_never`, `two_lights_slip`), and flows with one. This is not rare, and a vacuum does not last with it. It also runs back: a whole turn of light and matter can go out to nothing, with the same amplitude. This is for the step that must hop. **For a vacuum that lasts the slip has to be closed or rare.** One pulse of one total closes it, and then the clock pays for nothing (`E8Action.OnePulse`). Which step E8 has is open. The phase for new records comes from light that is there: two waves of light go over to a pair, by number, with nothing driven by hand (`tools/whole_turn_slip.py`).

## Does a tick have to be a hop?

**No** (`ClockStep`). The clock asks that its reading goes on by one at each tick.

| | Hop by a forward root | Hop by a silent root |
| --- | --- | --- |
| Which roots | Six, one for each way along an axis | The twelve slice roots, `√2` hops each (`silent_moves`) |
| What moves the clock | The hop itself | One step that stands still and that all take. It costs nothing (`TickCount.in_step`) |
| Can the field refuse the hop? | No | Yes |
| Is a bill kept? | No, if light goes over to a pair (`E8Action.OnePulse.forced_or_kept`) | Yes, for one pulse (`on_e8`) |
| Whole-turn slip | Much, by number | Never, for one pulse |
| Limit of one hop for each tick | Strict (`Space.one_hop`) | Not strict. The speed is a rate |

* **No order of the slice reflections is fair**, but for the one that does nothing (`only_idle`). So if nothing from outside may choose, they act at once.
* **Which of the two E8 takes is not proved.** That a vacuum lasts speaks for the second.

**Light on the twelve** (`SilentLight`, `tools/silent_light.py`). The links are those that matter hops, and the least loops are triangles.

| Question | Answer |
| --- | --- |
| How many waves of light go to rest? | Two, and they are round by number. Of six numbers at a place three cost nothing (`flat_iff`), and one of these is a change of frame. Three more waves do not go to rest |
| Do two waves of light go over to a pair? | **Yes**, by number. At long waves it is the amplitude of smooth space, to `0.4 %` |
| Does the vacuum last? | Yes. The bill is kept (`ClockStep.on_e8`) |
| What sets the speed of light? | Slower than matter, and fast charges give it off. Faster, and one wave of it breaks up into a pair. So for light matter the two are the same, up to a part of the order of `m` |
| What fails? | At the short end not all last. With the link of `E8Action.LocalUnitary` very fast charges slow down. With a smaller even term short light breaks up |

## Which way does it go?

**Making and ending a pair are one event, run in two ways.** Each has the same share (`PairRecords.goes_up`, `goes_down`). What differs is who pays or is paid.

| Event | More records | Fewer records | Who is on the other side |
| --- | --- | --- | --- |
| Light and a pair | Two waves of light go over to a pair | A pair goes over to light | Light |
| Whole-turn slip | Nothing goes over to light and matter | Light and matter go over to nothing | The clock. Only if the step of E8 allows it (`E8Action.OnePulse`) |

**The event is not a node.** What goes back and forth is no held record. A held record keeps its weights (`PersistenceMechanics.HeldRecord.never_moves`). Where two parts go back and forth, the even mix of them is held, and in it nothing goes either way (`PersistenceMechanics.Direction.mix_held`, `mix_still`). A pair that gets out and parts is two held records (`PairRecords.both_last`).

**What decides the way** (`PersistenceMechanics.Direction`, for any two parts that exchange):

| What | What it does | Pillar, as a reading |
| --- | --- | --- |
| **Step with the neighbours** | The strongest. It works in first order, and it can force each way. Neighbours in step with each other add up: `n` of them drive `n²` times as much as one (`in_step`). The phase between them and the part says which way (`even_weights`) | Protocol |
| **Room** | It works in second order. With no phase to go by, the net flow is from the fuller part to the emptier one (`no_phase`). An empty part can only gain (`from_empty`) | Capacity |
| **Whether it comes back** | Two parts alone go back and forth without end. To go on in one way needs new room at each tick (`PersistenceMechanics.DecayRoom.one_slot_each_tick`), and a pair that parts has it (`PairBirth.undone_tail`) | Margin |

So neighbours in step can start growth or decay, and room makes it last. For light this adds up. For carriers there is a limit: a wave that is taken takes no more, so full neighbours block and do not push. **Not shown:** that light on E8 comes in step by itself.

## Three ways from one to two

| | Division of one | Separation of two | A pair from the lower waves |
| --- | --- | --- | --- |
| What is there before | One carrier | Two carriers in one place wave, with the two spins (`OneToTwo.two_at_one_place`) | The lower waves, all taken. This is chosen by selection and not forced |
| Is there an event? | **No, at no rate.** A full turn is `−1` for one carrier and `1` for two (`one_never_two`) | **Not in the existing moves.** A move that does not read the spin keeps the two together (`same_move`), and so does each native program (`Division.lines_never_part`) | **Yes, if the links are driven.** One tick with the phases `θ` takes the share `1 − (mean θ)²` up (`PairRecords.goes_up`) |
| Where the phase comes from | Nowhere. A free wave of matter has less than two of its kind, at each momentum (`matter_no_room`) | None is needed | The links. Two waves of light have enough at each price in the window (`two_enough`). By number they do, in second order (`WholeTurnSlip`) |
| What the two can keep | – | Each has all six pillars | Each has all six pillars in motion (`both_last`). At rest the two sectors have no unequal drives (`rest_same_drive`) |
| Narrowest missing premise | None. It is closed | A move that reads the spin | Which step of links and matter E8 has. With the six ways of `PortCoin` the event is there, by number |

* **A whole turn of phase helps in none of them** (`OneToTwo.no_wrap`). The bill reads the phase that is not wrapped.
* **Rates of the rest update and phases of the walk are not to be added.** They are two steps, and no change of the basis makes them one (`OneToTwo.different_steps`).
* **The empty place is a record of the many** (`PairRecords.vacancy`, `vacancy_wave`). It turns with the conjugate step. With no other carriers there is nothing to read.

**The way back.** The inverse step takes the same share down (`goes_down`). The phase and the momentum go to the links, and the number of carriers is as before. The two are no longer read apart, and the whole has lost nothing. So a record can end while the whole can be undone. That it stays ended needs room without end (`PersistenceMechanics.DecayRoom.finite_no_law`). An open supply is not needed for this.

| What is counted | Division | Separation | Pair |
| --- | --- | --- | --- |
| Vacuum sites | Same | Same | Same |
| Occupied carriers | Same | Same | Same |
| Held excitations | Same | Same | Two more |
| Records at a place | Same | Same | Not shown. A kick can take moving matter to a closed flow (`Circulation.leak`) |
| Needs a second vacuum site | – | Yes, to part | Yes. A momentum needs more than one site |

**What the events do.** Before this table was made some of them were called births.

| Module | Before and after | Kind |
| --- | --- | --- |
| `Birth.number_kept`, `clocks_le` | Lists of messages with one sum | Conservation of a sum |
| `Birth.rest_splits`, `Split` | One message, and two with its sum | A way to write it. No event |
| `Birth.native_cannot_copy` | Values in cells | Conservation of cells |
| `Birth.copy_by_meeting`, `SplitRecord` | Two messages, and two with a rest. Or a third one that comes out changed | A change of what a message holds, on the premise of a meeting |
| `Reproduction.root_writes` | One address, and the same address | A write inside one node |
| `NewNodes` | What a new node would do | No event |
| `PairBirth`, `PairRecords` | All lower waves, and an upper wave with an empty lower place | **Two held excitations more**, with the carriers kept, if the links are driven |
| `Opening`, `OwnRoute`, `CoherentOpening` | Four channels at one site, and at four sites | A change of occupied sites, with the cells kept |
| `ClosedStart`, `Spread`, `Meeting.never_in_step` | A fixed number of nodes | Motion. No birth |
| `Meeting.fuse_iff` | Two steps, and one with their sum | A way to write it. No event |
| `Division.smallest` | One site with a live and a record channel, and two sites with one each | A record parted from its reference. Neither half has a pair for Protocol (`live_alone_none`) |

**So no module of this library shows one record that becomes two records of its kind, or one that ends for good, in a closed world.** What is shown is how carriers, waves and places change, and that a driven tick makes a pair.

**The way back.** If two records become one and nothing is lost, a rest has to hold what is missing (`Population.fusion`). A division is this event backwards, and it uses up the rest.

| What seems to end | What it is |
| --- | --- |
| A cell gets empty | Its content is in another cell |
| A record can no longer be found at its place | It is read somewhere else. Its number is the same |
| Its reference is parted from it | Protocol fails (`Division.live_alone_none`) |
| Two become one | A rest holds the difference |
| It decays | It gives weight to fresh room, one slot for each tick (`E8Action.Execution.HandoffUpdate`). With finite room it comes back. What lasts needs a loss (`PersistenceMechanics.Capture.lasting_needs_loss`) |

**More nodes, or more distance?** `Spread` and `OneLaw` need a fixed number of nodes and no birth. `WaysToGrow` bounds the total of anything at addresses by the spread. More records need more room, and the update makes none. So the growth of the distances says nothing on the number of nodes, and the other way round.

## What the modules are

No result here on growth, shift, brightness or rulers imports a model of a charge on links. Those models are in E8Action.

| Kind | Modules |
| --- | --- |
| PM on any world | `Growth`, `Alike`, `Differences`, `Smallest`, `Shares`, `Stretch` |
| E8 geometry of ticks, steps and splits | `TickCount`, `TickRecord`, `RestTicks`, `Relative`, `Meeting`, `Space`, `StepCharge`, `TickSpeeds`, `Split`, `Spread`, `Volume`, `Seed`, `Release`, `Opening`, `OwnRoute`, `CoherentOpening`, `ClosedStart`, `OwnTurn`, `AllAxes`, `QuietNode`, `RestScale`, `PortRoots` |
| What the clock asks of a step, and light on it | `ClockStep`, `SilentLight` |
| From one record to two | `OneToTwo`, `JointEnds`, `PairRecords`, `FullTurn`, `WholeTurnSlip` |
| Limits of the native machine | `Division`, `SplitRecord`, `Birth`, `Region`, `Reproduction` (from `NativeCarrierState`, `HomogeneousRouting`, `InBandRootReadout`) |
| Growth and the sky, on named premises | `WaysToGrow`, `Ceiling`, `TwoAccounts`, `Waves`, `Continuity`, `Observer`, `Redshift`, `Brightness`, `LinkShift`, `OneLaw`, `LoadCurve`, `LoadedLight`, `Ruler`, `Flow`, `KeptStep`, `PairBirth`, `Fill`, `CellReadings`, `Quadratic` |
| Loads and pushes, on the field law | `Pull`, `Neighbours`, `NewNodes`, `Horizon`, `MovingPull` |
| What does not grow, or need not | `Still`, `ClosedStart.small_world`, `WaysToGrow.needs_finite` |

| What is concluded about the sky | Rests on |
| --- | --- |
| Rate times age between `2/3` and `1`, slowing between `0` and `1/2` (`OneLaw`, `LoadCurve`) | One start, kept steps of slow records (`KeptStep`), and the inverse square law of the load (`E8Action.CapacityMetric`) |
| No push (`Horizon`, `MovingPull`) | The field law at each site, one `Λ`, a site with a finite capacity |
| `q₀` with no slowing (`LinkShift`) | Free waves of light and matter, a price in the window |
| Brightness (`Brightness`, `LoadedLight`) | Energy is phase, a source with no preferred direction, light by the metric of own clocks |
| Along and across (`Ruler`) | Light and rulers by the metric of own clocks, even matter. **Not** on the length or on brightness |

## All the ways to grow

| Result | Theorem |
| --- | --- |
| A world comes back, perhaps at another place, or it spreads past every bound for good | `WaysToGrow.back_or_spread` |
| With finitely many contents at an address, nothing grows without end unless the spread does | `WaysToGrow.only_spread` |
| **Without finitely many contents there is a third form:** the cost at some address passes every bound. A top on that cost gives the old list back. The premise can not be dropped | `WaysToGrow.three_forms`, `with_top`, `needs_finite` |
| A model with the third form: a charge that goes straight on, on links with no top. It obeys PM's three requirements and Gauss, and nothing spreads. With a top on each link it does not | `E8Action.PortWorld.straight_grows`, `straightWorld`, `no_finite_code`; `E8Action.FiniteWorld.turn_returns` |
| The laws against a push say nothing about an even pattern | `MovingPull.even_wave_free`, `Horizon.even_load_free` |
| The spread is at most in proportion to time, and each total at most a power of it | `WaysToGrow.reach`, `totals` |
| What is read at one address has finitely many values, so it has a top | `WaysToGrow.few_readings`, `reading_top` |
| The common rest phase does not grow: it was never smaller, and it cannot drift | `RestScale.never_smaller`, `no_drift` |
| New records of matter are paid with phase, so their number has a top | `KeptStep.few_records` |
| Nothing fixes the amount of matter. It is a part of the start | `LoadCurve.any_load` |
| **The two numbers of the growth lie on one curve, whatever the load is** | `LoadCurve.one_curve`, `curve_point`, `curve_falls`; `e8p --growth` |
| The share of curvature is one less twice the slowing. A flat sky has the slowing `1/2` and the rate times the age `2/3` | `LoadCurve.curved_share`, `flat_iff`, `flat_age` |
| Heavy records that turn into lighter ones speed the spread up once and not for good | `KeptStep.only_once` |
| The spread has three directions in space and three that space does not see | `WaysToGrow.hidden_iff`, `hidden_reached`, `ticks_hidden` |
| A record that keeps its generation at each tick can take only the six hops and the stay. The other 15 ticks change it. No known step mixes hops and stays, so no such record spreads in the hidden directions | `WaysToGrow.label_ticks`, `one_hidden`; `E8Action.StayStep.one_sector_no_stay`, `addressed_iff` |
| What hops with the 24 roots of spacetime, as light, matter and the walk of the particles do, has no hidden spread | `WaysToGrow.matter_stays` |

**Premise:** an address has finitely many contents, and one of them is blank. The table with the status of each way is in [TODO](TODO.md).

## Two accounts of growth

Most of this library belongs to one of two accounts. They are two systems (`TwoAccounts.one_event`, `curvature_differs`). Read this before the tables below.

| | A. Nodes move apart | B. The measure of space changes |
| --- | --- | --- |
| What grows | The distance between nodes | The size `a` of a cell, for nodes that keep their places |
| Rests on | Steps that differ, and a kept sum | Volume counts events. This is the premise of the gravity law in `E8Action.CountedEvents` |
| Law | `a` in proportion to time | `3H² = ρ + Λ` |
| Modules | `Relative`, `Space`, `Spread`, `Quadratic`, `Volume`, `Observer`, `Flow`, `Ceiling` | `Growth`, `Continuity`, `Waves`, `Shares`, `Region`, `Smallest`, `Fill`, `Differences` |
| `Λ` | Has no place | Zero, or the mean load of a closed lattice. Neither pushes (`Horizon.no_even_push`, `Neighbours.never_pushes`) |
| Weak point | It has no load, so nothing pulls | E8 does not supply the sites that it counts. With a kept load nothing stretches, and a stretch has the top `5.2` (`Fill.kept_share`, `stretch_has_top`) |

**The sky is account A.** Light goes a fixed part of a cell for each tick, and volume counts events. Then a cell keeps its length while its load is kept. To stretch, each site has to use more and more capacity, and a full refresh ends this at `5.2`. The measured shifts go above `1000`. So account B is not the growth of the sky on E8. Its results stay correct for a factor `a` that is given.

**One law holds both.** If nodes pull each other as the inverse square, a length between them obeys `3H² = ρ + Λ + 3E/x²` (`OneLaw.one_law`). `E` is what is left of the steps after the pull, and it is kept (`energy_kept`).

| Case | Account | Theorem |
| --- | --- | --- |
| No load, `Λ = 0` | A | `OneLaw.only_motion` |
| `E = 0` | B | `OneLaw.only_stretch` |

So two numbers are left to find: the load `ρ`, and `E`. With own clocks `E` shows as the bend of the slices (`TwoAccounts.own_clocks`). B has `E = 0` because its slices are flat and alike everywhere (`Alike.alike_form`).

**What moves apart has to be records.** Settled ticks have eleven steps in space. So single nodes from one place are at eleven places at most, however many they are (`OneLaw.eleven`, `few_places`). Packets have more speeds.

**What pulls?** The field of a load answers the load less its mean, since the lattice Laplacian adds up to zero (`E8Action.CapacityMetric.closed_background`). So an even load on all sites does not pull (`Pull.even_is_flat`). But that is not the case of nodes that move apart:

| Question | Answer | Theorem |
| --- | --- | --- |
| Do nodes that move apart stay neighbours? | No. A link joins two sites one hop apart, and does not go with a node | `Neighbours.link_ends`, `nodes_part` |
| Can a load be even on all sites and thin? | No | `Neighbours.even_is_fixed` |
| What does a closed lattice add? | A constant `Λ = N/(2X³)`. It makes the pull weaker and never pushes. It balances the pull when the lattice is full | `Neighbours.background_const`, `never_pushes`; `Pull.partly_filled` |

**So for nodes that move apart, a load slows the growth, and nothing found here speeds it up.** The rate times the age is between `2/3` and `1` (`OneLaw.age_between`), and it is `1` with no load.

## Status by question

### 1. Does E8 itself grow? — Settled: no

| Result | Theorem |
| --- | --- |
| A history that does not repeat grows without bound, in both directions of time | `PersistenceMechanics.Growth.repeat_or_grow`, `both_ends` |
| To double the lattice breaks Causality. To double the circle breaks Conservation | `Stretch.doubling`, `doubling_torus` |
| No even stretch, and no slow linear growth of the number of sites | `Stretch.no_even_stretch`, `whole_rate` |
| An update that is alike everywhere keeps an alike state, and cannot act at one place | `Alike.alike_stays`, `no_single_place`, `pattern_returns` |

### 2. Do nodes have to move apart? — Settled: no. It depends on the start

| Result | Theorem |
| --- | --- |
| Two still carriers are a closed world of two states that obeys PM | `ClosedStart.small_world`, `small_symmetric`; `Still.still_world` |
| The weakest start for growth is one relative step in space | `Still.lasting_iff` |
| With no preferred direction: still, or open in three dimensions. Cost does not decide | `Still.still_or_open`, `cost_blind` |
| Four carriers of one label at one site cannot wait, if the world is closed, the rule is symmetric and the sum is kept | `ClosedStart.uniform_must_open`; `mixed_waits` for two labels |
| The small world turns its labels by its own events. Four carriers cannot | `OwnTurn.runs_itself`, `uniform_cannot`, `mixed_cannot` |

**Open:** why a world would start with four carriers of one label. No more geometry of E8 is expected to give it.

### 3. How do distances grow? — Settled, for nodes that keep their steps or meet at one place

| Result | Theorem |
| --- | --- |
| Three directions, one hop at most for each tick | `Space.axis_right`, `one_hop`, `spread` |
| Nodes that start together part in proportion to their distance. This is Hubble's law | `Space.scaling_in_space`, `Relative.scaling` |
| Some differences grow in E8 and not in space | `Space.hidden_growth` |
| `size = I + 2nJ + n²K`. The rate `K` is kept, whatever turns there are | `Spread.spread_law`, `ticks_spread` |
| The steps settle after a finite time | `Spread.settles`, `never_again` |
| `a'' = D/a³` with `D ≥ 0`, and never faster than time for good | `Quadratic.bend`, `length_bound` |
| Volume grows as `n³` with four nodes. No new node is needed | `Volume.volume_law`, `events_thin` |
| The squared step in space is kept in E8. Each kind of tick has an address that counts it | `Space.charge`, `StepCharge.kinds_kept` |

**Premise:** nodes change their steps only where they are together (TODO, Not needed for the growth).

### 4. What does an observer see? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| The shift depends on the relative motion only, and does not drift | On a premise: the clock is own time | `Redshift.relative_only`, `no_drift`, `echo_law` |
| Single ticks show `1/2`, `1` or `2` only | Settled | `TickSpeeds.single_ratios`, `Observer.no_slow_pair` |
| Slow records with a place: packets of the moving record. Their width stays a small share of the distance | Settled, for the moving record | `ParticleSubstrate.Packet.slow_packet` |
| Their clock is own time, to the order that is needed | On a premise: light is the wave without mass of the same Hamiltonian | `ParticleSubstrate.Packet.clock_slow`, `packet_shift` |
| The law of tick counts | Ruled out for packets, on the same premise | `Redshift.tick_law` |
| Brightness makes the distance look `K²` times as large, so `p = 2`. With no slowing an astronomer reads `q₀ = 0` | On the same premise, and a source that has no preferred direction at rest | `Brightness.weaker`, `spread_out`, `reads_zero` |
| Light on the links goes `√g` of a hop for each tick on long waves, in every direction | Settled, for each price `0 < g ≤ 1/3` | `LinkShift.ray_is_light`, `light_speed`; `light_pace` for `1/3` |
| With the laws of light and matter an astronomer reads `q₀ = 3g tan μ/μ − 1`, with `μ` the rest phase of the record that sends. In the window of prices this is between `cos² ν · tan μ/μ − 1` and `tan μ/μ − 1`, with `ν` that of the lightest charge. Both signs occur if the two are the same. The size is of the order `μ²`, below `0.0004` at one event for each refresh. So the law of light does not hide a speeding up | On the premises of `TickLight` and `ForwardStep.pair`, for free waves of both. A step of matter with a field is open (`E8Action.JointStep`) | `LinkShift.reads`, `seen_range`, `seen_own`, `both_signs`, `heavy_never`, `seen_small`; `never_speeds` for `1/3` alone |
| The distance from brightness is `(K² − 1)/2` of the age | On the same premises, with no load | `Brightness.curve` |
| **Matter makes a far light look brighter and never fainter.** The distance from brightness is at most that of an empty sky | On the same premises. For a source before the first focal point. Proved for an even sky, and for lumps if they only bend rays together and the speed does not fall along the ray | `LoadedLight.not_fainter`, `focus`, `ray_pulled`, `of_focus` |
| Such rays exist with no load and with each load. Each one ends: its length times the rate now is less than `1/2` | Settled | `LoadedLight.empty_ray`, `dust_ray`, `Pulled.short` |
| The size distance over `(1 − K⁻²)/2` does not bend up as long as it grows, for each amount of matter. Once it has stopped to grow it does not grow again. This tests the growth with no fitted slowing | On the same premises | `LoadedLight.never_up`, `falls_after`; `tools/supernova_test.py` |
| A ruler in the sky grows with it. Seen along and across, its length drops out, and the ratio is `(K² − 1)/2` with no load. Even matter raises it, up to `z = 4.8` | On the same premises, for even matter | `Ruler.scaled`, `length_drops_out`, `empty_ratio`, `matter_raises` |

### 5. How fast, and does it speed up? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| Rate times age is `1`, slowing is `0`, from one place | Settled for the length. A premise for the sky | `Observer.growth_rows` |
| The unit of time does not matter | Settled | `Observer.units` |
| For free nodes the slowing is minus the scatter over the flow | Settled | `Flow.slowing_is_scatter` |
| Held nodes that are set free make it speed up | Ruled out for a sky with one law. It would show as scatter | `Flow.one_law_no_slowing` |
| Trades at a distance make it speed up | Ruled out. They keep `K` | `Ceiling.trades_keep_rate`, `Flow.no_push` |
| New nodes make it speed up for good | Ruled out. They start one step from an old one | `Ceiling.births_no_faster` |
| With a load and `Λ = 0`, the slowing is between `0` and `1/2`, and it fades | On a premise: nodes pull as the inverse square | `OneLaw.slowing_between`, `slowing_fades` |
| Then the rate times the age is between `2/3` and `1`, from one place | On the same premise. Such growths exist for each load with `E ≥ 0`, and for no load with `E < 0` | `OneLaw.age_between`; `LoadCurve.falls_open`, `falls_flat`, `ends` |
| The four corners of a seed keep their shape under this pull | On the same premise | `OneLaw.equal_pull`, `tetra` |
| The cost of an arrangement pushes | Ruled out. A load is the capacity that a site uses in a tick, and this cost passes each capacity | `Pull.cost_overflows` |
| A load pushes only with a pressure below `−ρ/3` | Settled for this law. Nothing here has it | `Pull.push_needs_tension` |
| New nodes push | Only if they are not paid for and their number grows faster than the length. In a fixed space they only pull more | `NewNodes.pushes_iff`, `kept_never`, `unpaid_pulls` |
| Something raises `K`, in one law for all distances | Ruled out for births, meetings and steps that are not ticks, if the mean step at a place is kept. A kick would have to grow with the distance | `Flow.parts_at`, `same_rate`, `needs_kick` |
| The mean step at a place is kept | Settled for slow records, if the rule of an event is the same at each place and tick. The weight of a step is `tan μ`, with `μ` the rest phase | `KeptStep.kept_turn`, `weight`, `same_kinds` |
| The `43` ticks of a refresh do not spoil this. The momentum does not see them. The phase is kept for changes of less than `6` events, also if a rule reads the clock | Settled, for slow records | `KeptStep.with_clock`, `kept_slot`, `kept_light` |
| Records that turn into lighter ones push the sky | True, but the gain is at most `tan μ/μ` in all. It is `1.0002` at one event for each refresh | `KeptStep.parts_push`, `push_bound` |

`e8p --growth` prints the curve beside the measured values. The rows are not scored. **It does not fit the data** (TODO, Against the data). The premises are in SCOPE (Cosmology).

### 6. How large is `Λ`? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| `3H² = ρ + Λ` with one constant | On the premise that volume counts events | `Growth.expansion_law` |
| A price of the vacuum cannot set `Λ` | Settled | `Growth.vacuum_price_drops` |
| `Λ ≥ 0` if the size passes every bound | Settled for this law | `Region.lambda_nonneg` |
| `Λ = 0` if `a` grows as a power of the time at most, and the load thins out | Settled for this law | `Ceiling.lambda_zero`, `no_steady_rate` |
| **A site has a finite capacity, so nothing pushes, for good or for a time.** On E8 a push is a used capacity that grows as the square of the distance, with no matter there | On a premise: the field law at each site, with one `Λ` for all sites | `Horizon.no_even_push`, `no_push_below`, `free_is_load` |
| A push of the rate `h` reaches no farther than `1/h` | Settled, on the cubic lattice | `Horizon.push_radius` |
| A field that changes with time does not help. The load fixes the pull at each tick | On the premises of `LinearGravity`, for small ripples. For an even sky the exact law has one `Λ` for all time | `MovingPull.load_now`; `Growth.expansion_law` |
| Tame distances alone do not exclude a push for a time. In our gravity a thing can go away at a constant rate of its own time on a fixed lattice, with a clock that has no floor | Settled | `Horizon.own_rate`, `tame`, `no_floor` |
| The slowing of clocks by matter is in the growth law already. Matter that thins out adds nothing | Settled, for the static metric | `Horizon.own_law` |
| Distances, with births, are such lengths | Settled | `Ceiling.births_no_faster` |
| Counts of addresses are too, in all eight directions. In a lattice the order of the steps does not matter | Settled | `Ceiling.few_addresses`, `addresses_tame` |
| Rulers that shrink do not help. The shortest is `√3/2` of a hop | Settled | `Ceiling.ruler_tame`, `ruler_least` |
| Other clocks do not help, if they do not run slower without end | Settled | `Ceiling.clock_tame` |
| Speeding up for good without `Λ` | Possible for a length that counts more than distance: `tᵏ` has the slowing `1/k − 1`, and then the rate times the age is `k`. Nothing says that an observer reads one | `Ceiling.power_slowing` |

### 7. What happens to what is inside? — On account B

All of this rests on `Growth.expansion_law` or on a factor `a`. That is the case `E = 0`. With `E > 0` the thinning stays the same for a given `a`, but `a` grows by the law above.

| Result | Theorem |
| --- | --- |
| Matter thins as `a⁻³`, light as `a⁻⁴`. The slowest wins | `Continuity.matter_continuity`, `Waves.light_density`, `Shares.slowest_wins`, `life` |
| Lasting loss needs more sites, but only as the logarithm of time | `Region.decay_adds_sites`, `logarithmic_loss` |
| Small differences grow with `a` in the matter era, and freeze after it | `Differences.difference_growth`, `grows_with_size`, `frozen` |
| Flat slices, a load and a clock that never stops allow no smooth smallest size | `Smallest.no_turn`, `stopped_turn` |
| The top does not come from the count of volume. For any count a cell stretches by `688` at most, and by nothing if the rest phases and light are the same at each tick | `CellReadings.fixed_length`, `top_any_count` |
| The count of volume gives the measured gravity if a load stretches a cell along the radius only. Stretched alike in all directions it bends light by `1.17″` at the sun, and the measured bend is `1.75″` | `CellReadings.volume_iff`, `not_both`, `sideways`; `E8Action.CountedEvents.metric_of_count` |
| Empty space has the factor `1`. A load changes it, by `5.2` at most | `Fill.empty_unit`, `load_sets_length`, `stretch_has_top` |

### 8. How can a seed open? — On a premise

A seed is one sum that comes apart into the four ticks of a tetrahedron.

| Result | Status | Theorem |
| --- | --- | --- |
| The tetrahedron is the least frame with no preferred direction | Settled | `Seed.least_frame`, `Volume.four_even` |
| The sum fixes the picture | On a premise: all parts are forward roots | `Seed.forced`, `seed_opens` |
| With silent roots a line and a plane are possible too | Settled | `Release.line_tree`, `plane_tree`, `pm_permits_all` |
| The "released cost" is work | Ruled out. It is the overlap of the ticks | `Release.cross_terms`, `same_bill` |
| The cheap seed (cost `12`) opens by a symmetric rule to one frame | Ruled out. It has six frames | `Opening.cheap_cannot`, `counted` |
| All six frames at once | Possible as an entangled state. No known event makes it from one frame | `CoherentOpening.kept`, `cannot_reach` |
| The seed of cost `20` opens with no choice | Settled | `Opening.dear_opens`, `Seed.one_way` |
| The machine can part four channels of one site | Settled | `E8Action.SiteSeparation.tetrahedron_reached`; `OwnRoute.opens` |
| Rules that prefer no corner: all stand still, or all go their own way | Settled | `OwnRoute.rules`, `forced_iff` |

**Open:** why the four channels are at one site at the start.

### 9. Can one node become two? — Partly settled

| Result | Status | Theorem |
| --- | --- | --- |
| One tick becomes two | Ruled out, if the sum is kept | `Birth.one_stays_one`, `number_kept` |
| The machine copies from one cell to another | Ruled out | `Birth.native_cannot_copy` |
| The root event copies inside one address, at no cost | Settled | `Reproduction.root_writes` |
| `rest` is the sum of two ticks that go to opposite sides, at no cost. No event is shown that parts them | Settled | `Birth.rest_splits`, `RestTicks.rest_tips` |
| PM asks for more nodes | Ruled out | `Birth.closed_world` |
| PM forbids more nodes | Ruled out | `Reproduction.more_nodes_obey` |
| A new node is linked at its birth, since it lands on a site with its links. If it is paid inside a region, nothing changes outside | Settled | `NewNodes.born_linked`, `paid_inside` |
| An event of E8 on two addresses | The hop on a link. It makes a pair of records, and no new carrier | `PairBirth.opens`, `two_lights` |

### 10. What happens when nodes meet? — On a premise

The premise is that a meeting keeps the sum of the steps, and that a carrier acts by the reflection in its own root.

| Overlap `r · s` | What can come out | Theorem |
| --- | --- | --- |
| `2` | They are in step and stay so | `TickRecord.in_step_blind` |
| `1` | The same two steps | `Threshold.narrow` |
| `0` | Two steps at a right angle, in 7 ways | `Threshold.right_angle` |
| `-1` | The same overlap, or one step for both. To join gives back one minimum | `Threshold.wide`, `Meeting.fuse_iff` |

| Result | Theorem |
| --- | --- |
| The relative step keeps its size. Two nodes do not fall in step by themselves | `Meeting.kept_rate`, `never_in_step` |
| Joining needs a step across both D₄s | `Meeting.fuse_needs_bridge` |
| Two nodes that trade at each tick hold each other | `Space.swing_returns` |
| What can form can break, and what lasts needs a loss | `PersistenceMechanics.Capture.no_entry`, `lasting_needs_loss` |
| A third message can record a split, for one minimum. The reference update cannot | `SplitRecord.odd_records`, `record_price`, `only_moves` |
| A neighbour records exactly if its tick is one minimum out of step | `TickRecord.who_records` |

### 11. What is a tick? — Settled

| Result | Theorem |
| --- | --- |
| One address of cost `14` counts the ticks, without end. No forward history comes back | `TickCount.ticks`, `never_home` |
| Of the 22 ticks two stand still in space, eight go `√3/2` of a hop, twelve go one hop | `TickSpeeds.speeds` |
| A node at rest needs two of the six spacetime ticks | `RestTicks.rest_ways` |
| Nodes in step have no distinction in their tick | `TickCount.in_step` |
| The clock does not ask for a hop. Twelve roots move in space and do not move the clock | `ClockStep.silent_moves`, `on_e8` |
| One tick stands still and is at a right angle to all of spacetime. Light on the spacetime D₄ passes it with no change on either side. No other tick has this. If each reflection is allowed it turns quarks into leptons. A meeting that is blind to the local frames keeps the charge, and then matter passes it with no event too. It keeps its place for ever, and no wave carries it. So it cannot go with a sky, and it is not the dark matter of galaxies | `QuietNode.quiet_tick`, `light_passes`, `only_quiet`; `ParticleAction.DarkStep.quiet_changes`, `ParticleAction.ChargeMeeting.quiet_passes`; `QuietNode.keeps_place`, `no_phase`, `no_sky` |
| A rule that is the same for each half turn serves the three axes of space and never the axis of rest | `AllAxes.three_axes`, `own_axis`, `rest_stays` |
| Single vector carriers have no transverse wave along an axis, for any mixing at a site. | `AllAxes.no_transverse` |
| A node loads its place by the same amount at rest and in motion. Its field moves with it. The load fixes the pull at the same tick, whatever moved before | `MovingPull.field_moves`, `load_now`, `two_potentials` |
| The pull has no wave of its own. Only the two waves across travel. A pull that travels by itself would be a third | `MovingPull.no_scalar_wave`; `E8Action.LinearGravity.null_waves` |
| Charges of both signs cancel on a closed lattice, so the electric force does not act on the growth of the whole | `E8Action.ResponseLaw.response_source_neutral`, `Pull.even_is_flat` |
| Light is a phase and a rate on the links that ticks use, one hop along an axis, and not on the links of space. There it has the cone of matter, at the price `1/3`, which is the end of the prices that hold (`E8Action.ShortestWave`) | `E8Action.TickLight.same_cone`, `slice_falls_behind` |
| A split of twice the least cost is free, in 7 ways that are alike | `Splitting.free_iff`, `Split.even_split`, `split_entangled` |

## Tried and removed

These were closed and nothing uses them. The proofs are in git at `371d6d5a`.

| Attempt | Result | Module there |
| --- | --- | --- |
| Slow records from ticks alone: a ring that passes its steps on | It can be as slow as we want, but it has to be set at the start. Packets do the job (`ParticleSubstrate.Packet.slow_packet`) | `SlowRecord` |
| A rule with no names that trades steps | Pairs form, hold and break. They are not slow, and a slow ring cannot start by itself | `Trade` |
| Records that break up push the sky | No. The centres go on as before | `SlowRecord` |
| Gaps in the links weaken the pull, or look like dark mass | No. All links of the machine are active, and what goes out is the source inside | `ActiveLinks` |
| Single events change the law with distance | No. The mean goes as the chance, for each answer | `RareEvents` |
| `Λ` from the scatter of the count in a cone | It is a steady term `c/t²`, so the growth is that of matter alone | `CountScatter`, `tools/cone_count.py` |
| The cost of an empty cell drifts with the age of the world | No. A cell has finitely many states | `EmptyCell` |
| A pull that travels by itself | It has a third wave, and on a closed lattice it passes each capacity | `MovingPull.runs_away` |

## The words

| Word | What it is here |
| --- | --- |
| Address | A vector of E8. Nothing has to be there |
| Root message | A step of the least cost. A tick is one that moves the clock by one |
| Channel, cell | One register `X × C` of the reference machine |
| Held record | An `AdmittedExecution`: a state, an update and a reading with six pillars |
| Persisting node | A held record with its reference, read from its own update. See [What a transition is](#what-a-transition-is) |
| `I`, `J`, `K` | Over all pairs: the squared distances, the trend, the squared relative steps |
| `H`, `q₀` | `a'/a` and `−a a''/a'²`. Units `8πG = 1` |

## The six pillars

There are two systems here: the whole that grows, and one new pair of occupied waves. The first set, of 24 December 2026, was about new sites of the lattice. It was removed because E8 is fixed (git: `2a28737e`, removed in `f60b5be8`). These two take its place.

**A pair of occupied waves** is made by a transition (`PairBirth`). The hop on a link takes a carrier from a lower wave to an upper one, and the empty place it leaves is the second. That each of them persists by itself, in motion, is in `PairRecords.both_last`. No carrier is made and nothing is copied.

| Requirement | Pillar | In the birth | Status |
| --- | --- | --- | --- |
| Finiteness | Capacity | An empty upper wave, one step away at most (`NewNodes.born_linked`) | Proved |
| Finiteness | Margin | The two have parted. The chance to be undone later goes to zero (`PairBirth.undone_tail`) | Proved, if a chance is at most one over the volume |
| Conservation | Map | The totals of charge, momentum and phase stay (`KeptStep.kept_turn`, `ParticleAction.ChargeMeeting.blind_keeps`) | Proved, if the rule is the same at each place and tick |
| Conservation | Protocol | The hop on a link. If the links change, a lower wave has an upper part (`PairBirth.joins`, `opens`). The share that goes up is `PairBirth.chance_eq` | Proved. The lower waves are taken, because that is the state of least phase (`PairBirth.least_filling`, `only_filling`), and it has no charge (`neutral`) |
| Causality | Governor | One wave of light has nothing to spare (`PairBirth.one_light`), two have enough (`two_lights`) | Proved |
| Causality | Toll | Two rest phases at least (`PairBirth.pair_least`). So the number of records has a top (`KeptStep.few_records`) | Proved |

**The whole.** Candidate readings. The system is a set of nodes, and its state is their differences. Its Capacity is the spread (`WaysToGrow.only_spread`).

| Requirement | Pillar | Between meetings | In a meeting |
| --- | --- | --- | --- |
| Finiteness | Capacity | Finitely many differences cost less than a bound (`Relative.pair`) | The least cost is 2 (`Splitting.least`) |
| Finiteness | Margin | No reserve is needed with no disturbance (`MinimumMargin.optimalGain`) | Joined nodes are one minimum away from parting (`Splitting.minimum_whole`) |
| Conservation | Map | Each node keeps its step | The sum of the steps is kept. Both are proved for slow records (`KeptStep.same_kinds`), and are a premise for single ticks |
| Conservation | Protocol | Different steps drift apart, which is `Pillars.decoherence` | The overlap is kept (`Meeting.kept_overlap`) |
| Causality | Governor | A tick is a forward step (`TickCount.forward_one`) | Only an overlap of `-1` lets two join (`Meeting.fuse_iff`) |
| Causality | Toll | One event for each tick | Falling in step costs at least one minimum (`Meeting.in_step_price`) |

## Premises

| Premise | Used in |
| --- | --- |
| Only differences are states. A step costs its norm | All of account A |
| The distance in space is what the slice roots of the clock-aligned D₄ see | `Space` |
| A meeting keeps the sum of the steps. Two nodes that join count as one | 3, 9, 10 |
| Nodes change their steps only where they are together | 3 |
| A carrier acts by the reflection in its own root, and gives off a copy | `SplitRecord`, `OwnTurn` |
| A record is where its phase is stationary, and a spectral line follows its phase | 4 |
| Light and matter move as free waves by `TickLight` and `ForwardStep.pair`. The price is in the window `cos² ν/3 ≤ g < 1/3` (`E8Action.LightPrice.gives_off`, `ShortestWave.all_held`) | `LinkShift` |
| All nodes start at one place | 5 |
| Nodes pull each other as the inverse square. The static round load of `E8Action.CapacityMetric` has such a potential | `OneLaw` |
| Volume counts events | Account B, and the gravity law of `E8Action` |
| The rule at a site is linear in second differences | `Growth`; `E8Action.FreeFall` |
| The start is alike at every site, or repeats on some large scale. A site has finitely many states | `Alike`, `Region` |
| Energy is phase for each unit of time | `Waves` |
| Forward support is a separate reading (SCOPE, Forward split support) | `Seed`, `RestTicks` |
