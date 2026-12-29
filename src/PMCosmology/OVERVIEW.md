# PMCosmology — overview

The arithmetic is proved. Each reading of a number as an amount of matter is a premise
([SCOPE](../../SCOPE.md#cosmology)).

| Result | Theorem | Status |
| --- | --- | --- |
| Dark count `248/48 = 31/6` | `Composition.darkRatio_eq` | Exact count. The reading as dark to ordinary matter is open. |
| Count without the active labels, `25/6` | `Composition.dark_count_check` | Exact. The choice between `31/6` and `25/6` is open. |
| Corrected dark count, `5.3775–5.3776` | `Composition.omegaRatio_bounds` | The correction `1 − χ/Δ + α` is assigned. |
| Ordinary matter is `6/37` of all matter | `Composition.baryon_fraction_of_cold_matter` | Follows from `31/6`. |
| Ordinary matter is `3/37` of the budget at equality | `Composition.baryon_fraction_at_equality` | Follows from `31/6`. |
| Matter overtakes light at `1 + z = ρ_m/ρ_r` | `Composition.equality_redshift` | Derived from the two thinning rates. |
| `z_eq = 1075π` | `Composition.z_eq_bounds` | Assigned. e8p shows it and does not score it. |
| Baryon excess `J/(16168π)` | `Primordial.baryon_ratio_reduced`, `baryon_windows` | Adopted formula. The matrix `J` gives `5.93×10⁻¹⁰`. The older geometric `J` gives `6.07×10⁻¹⁰`. |
| A kept baryon count never changes | `Primordial.conserved_baryon` | Derived. CP violation alone makes no excess. |

# The sky (parked)

This part is in the folder `Sky/`. It is parked until the libraries of PM on E8 are done ([TODO](TODO.md), item 4). It began with a smooth sky and not with a record and its priced acts, and each result rests on premises. Names that are not found here are in E8Transitions or E8Action.

## What an observer sees


| Module | What it has |
| --- | --- |
| `LoadCurve` | Rate times age against slowing, as one curve with no free number. `e8p --growth` prints it |
| `Brightness`, `LoadedLight` | How bright a far light looks, with no load and with matter on the way |
| `Ruler`, `SeenByAtoms` | One length seen along and across, with things that move apart, and with a free share that falls |
| `OnePlace` | Things that keep their steps in an even sky started at one place |
| `Shares` | Which part of the budget wins as space grows |

## Against the data

**The growth does not fit.** There are two kinds of test.

*Numbers that others fitted, with models that have dark energy* (`e8p --growth`). The slowing of the supernovae is below the range by `21` of its errors. This is an error of a fit with another model, and not a test of E8. A sky as flat as measured asks for the rate times the age `2/3` (`LoadCurve.flat_age`), and the measured value is near `0.95`.

*The measured distances themselves* (`tools/supernova_test.py`). A lower number is a better fit.

| | Supernovae, 1580 | Ruler of the galaxies, 13 | The same with no length, 6 |
| --- | --- | --- | --- |
| Standard model, one free number | `1386` | `11` | `6` |
| E8, empty sky | `1435` | `585` | `135` |
| E8, even matter, best amount | `1435`, with no matter | `232`, with `0.20` | `135`, with no matter |
| E8, best of every sky in which matter only pulls | `1418.5` | not done | not done |

* **For the supernovae the standard model is better by `48` with no matter or with even matter, and by `32` for the best arrangement that is allowed.** Matter helps by `16` at most, and not enough (`LoadedLight.never_up`, `falls_after`).
  * The best is the lowest value of the whole class: a knot at each measured shift, and each place of the widest `D`. An earlier value here, `1429`, was too high. It had `41` knots and did not let `D` fall.
  * **How sure is it?** The root of `32` is not a number of errors, since the two are not nested. So skies were made from the best allowed curve with the measured errors, and both were fitted. The gap was as large as the measured one in none of `1000`. It lies about `6` widths from their mean. With no matter it is about `7`.
  * **Taken alone the best curve is not a bad fit**: `1418` for `1580` numbers. The standard model is a much better one. This rests on the errors that the survey gives.
  * A drift of the brightness of the sources with age, by about a tenth of a magnitude, would remove the gap. If there is such a drift is disputed.
* **The ruler is the harder test, and it does not depend on what the ruler is.** The last column compares the ruler along and across at one shift. Its length drops out (`Ruler.length_drops_out`), also if it is not one length for all time. No brightness is used. With even matter E8 allows no less than `(K² − 1)/2` (`empty_ratio`, `matter_raises`). All six measured values are below this, by `1` to `8` errors.

**Where the misfit comes from.** The curve has no push because of `Horizon.no_even_push`. **That theorem is for a field at rest.** It says nothing on a change that is the same at all places and goes on in time (`Horizon.even_load_free`, `MovingPull.even_wave_free`). `EvenSky` has the law of such a change:

| A tick counts | Then the even sky obeys | Against the data |
| --- | --- | --- |
| Volume (`CountedEvents`). A cell keeps its number of events | `3H² = ρ + Λ` on flat slices, with `Λ` the kept bill (`EvenSky.volume_count`) | This is the law of the first row of the table above. It fits |
| Lines. `N b = 1`, as near a load to first order (`LoadedSite.outcome`) | `3H² = ρ + C/a²`. No push (`line_count`) | With no matter these are the flat slices with even growth, `1491` and `194`. It does not fit |
| Nothing. Nodes move apart in a space that does not change (`OneLaw`) | `3H² = ρ + 3E/x²` | The other rows. It does not fit |

* The growth speeds up exactly if a tick counts more than lines (`EvenSky.pushes_iff`).
* A push that is even in time and the push of a field at rest are one thing in two sets of names (`same_push`). A full site at `1/h` belongs to the names that stand still.
* **So the claim "nothing pushes an even sky" was too wide.** It holds for fields at rest, for motion, and for a tick that counts lines.
* **This is no prediction of the push.** Its amount is a part of the start, as the amount of matter is. And the count is not derived.
* **A top?** (`EvenSky.lasts`, `far_enough`). If light goes at the free share of a site, and each refresh keeps a free service, the stretch is below `5.2` in all time. The measured distances need `3.33`, and light that is older than `5.2` is seen. The used capacity is a reading that no operation of the machine gives, so this top is not derived.

**What an observer made of atoms sees** (`SeenByAtoms`), for a share that falls alike:

| Question | Answer | Theorem |
| --- | --- | --- |
| How does the line of an atom go with the share? | As `f²/(f + m/4)`. This is `f` for a light record. The part that differs is small only by what is measured: free fall limits `m` | `level_form`, `shift`, `shift_light`, `two_kinds` |
| What happens to light on the way? | Its turn from place to place and its units are kept, exactly, for each history of the share. A changing share is only another count of time for it | `light_goes`, `units_kept` |
| What is along over across? | `Δz/Δθ = H ∫ dK/H`. The size and the price of light drop out | `along`, `ratio_is` |
| With the law of lines and no load | `K log K`, with no free number | `lines_ratio` |
| With kept matter and light too, or any growth that only slows | Never below `K log K`. And no source is farther than in the coasting sky | `bound`, `kept_loads`, `distance_bound` |

Against the six ratios of DESI DR2 (`tools/seen_by_atoms.py`): `K log K` has `37`, the best of lines with matter and light `26`, and the best curve of any shape that obeys the bound `9`. So the ratios are against the law of lines, and by themselves not against each sky that only slows. The `1580` supernovae are: the best of **all** skies that only slow has `1490`, as the coasting one, and the law with a push has `1386`. **If the places stay and the share falls alike, the growth has to speed up, whatever its law is.**

**What others have guessed, against the rules of E8:**

| Guess | On E8 | Why |
| --- | --- | --- |
| Atoms shrink, and masses grow (Wetterich) | **In part.** With `N = f` and `b = 1/f` for all sites it gives what is seen. The price of the links has to follow, and nothing on E8 is known that drives it | `LoadedSite.alpha_stays`, `price_follows`; `SeenByAtoms` |
| `Λ` wanders by one over the root of the volume (causal sets) | **Does not hold** | It needs a count of events that scatters. A lattice has a fixed count in each region. What is left of the bill is kept (`EvenSky.bill_kept`), so it does not wander |
| The gap between the count on a surface and in the bulk drives the growth (Padmanabhan) | **Adds nothing** | It is the usual law in other words, with `Λ` put in. A site of E8 has its own capacity, so the native count is that of the volume |
| Distance is minus the logarithm of shared information (Cao, Carroll, Michalakis) | **In part**, by number | In the full lower waves of matter it grows along a line far beyond the size of a record, so it is a ruler of matter. For light records it goes as the logarithm of the distance |
| Clocks in voids and in walls run apart (timescape) | **Not tested** | A load at rest gives depths of `10⁻⁶` to `10⁻³`, far too small. It would need the share to fall at different rates in different places |
| Even coasting (`R_h = ct`) | **It is what E8 gives with the count of lines** | `EvenSky.line_count` with no matter. The measured ruler is against it |

## Two accounts of growth

Most of this library belongs to one of two accounts. They are two systems (`TwoAccounts.one_event`, `curvature_differs`). Read this before the tables below.

| | A. Nodes move apart | B. The measure of space changes |
| --- | --- | --- |
| What grows | The distance between nodes | The size `a` of a cell, for nodes that keep their places |
| Rests on | Steps that differ, and a kept sum | Volume counts events. This is the premise of the gravity law in `E8Action.CountedEvents` |
| Law | `a` in proportion to time | `3H² = ρ + Λ` |
| Modules | `Relative`, `Space`, `Spread`, `Quadratic`, `Volume`, `Observer`, `Flow`, `Ceiling` | `Growth`, `Continuity`, `Waves`, `Shares`, `Region`, `Smallest`, `Fill`, `Differences` |
| `Λ` | Has no place | Zero, or the mean load of a closed lattice. Neither pushes (`Horizon.no_even_push`, `Neighbours.never_pushes`) |
| Weak point | It has no load, so nothing pulls | E8 does not supply the sites that it counts. With a kept load nothing stretches, and a stretch has the top `5.2` if each refresh keeps a free service (`Fill.kept_share`, `stretch_has_top`), which is a reading |

**Why account A was taken, and why the reason does not hold.** Light goes a fixed part of a cell for each tick, and volume counts events. Then a cell keeps its length while its load is kept. To stretch, each site has to use more and more capacity, and a full refresh was said to end this at `5.2`, while the measured shifts go above `1000`. **But no operation of the machine uses up this capacity** (`LoadedSite`), so this top is not derived, and **account B is open again**. The measured ruler and the supernovae are on its side ([Against the data](#against-the-data)). Its results hold for a factor `a` that is given.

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

## Distances, by question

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
| Three directions, one hop at most for each tick | `Space.axis_right`, `one_hop`, `spread`. For silent hops: in proportion to time, with an edge that is not sharp (`Reach.edge`) |
| Nodes that start together part in proportion to their distance. This is Hubble's law | `Space.scaling_in_space`, `Relative.scaling` |
| Some differences grow in E8 and not in space | `Space.hidden_growth` |
| `size = I + 2nJ + n²K`. The rate `K` is kept, whatever turns there are | `Spread.spread_law`, `ticks_spread` |
| The steps settle after a finite time | `Spread.settles`, `never_again` |
| `a'' = D/a³` with `D ≥ 0`, and never faster than time for good | `Quadratic.bend`, `length_bound` |
| Volume grows as `n³` with four nodes. No new node is needed | `Volume.volume_law`, `events_thin` |
| The squared step in space is kept in E8. Each kind of tick has an address that counts it | `Space.charge`, `StepCharge.kinds_kept` |

**Premise:** nodes change their steps only where they are together.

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
| The mean step at a place is kept | Settled for slow records, if the rule of an event is the same at each place and tick. The weight of a step is `tan μ`, with `μ` the rest phase | `KeptStep.kept_turn`; `KeptRate.weight`, `same_kinds` |
| The `43` ticks of a refresh do not spoil this. The momentum does not see them. A step with a kept bill reads no place in the refresh, so the phase is kept in full. If a rule did read it, the phase would be kept for changes of less than `6` events | Settled, for slow records | `KeptStep.no_slot`, `with_clock`, `kept_slot`, `kept_light` |
| Records that turn into lighter ones push the sky | True, but the gain is at most `tan μ/μ` in all. It is `1.0002` at one event for each refresh | `KeptRate.parts_push`, `push_bound` |

`e8p --growth` prints the curve beside the measured values. The rows are not scored. **It does not fit the data** ([Against the data](#against-the-data)). The premises are in SCOPE (Cosmology).

### 6. How large is `Λ`? — On a premise

| Result | Status | Theorem |
| --- | --- | --- |
| `3H² = ρ + Λ` with one constant | On the premise that volume counts events | `Growth.expansion_law` |
| A price of the vacuum cannot set `Λ` | Settled | `Growth.vacuum_price_drops` |
| **`Λ` is the kept bill of the even sky, if a tick counts volume.** If it counts lines, this bill is no push | On the premise that the even sky moves by the cost of `CountedEvents` | `EvenSky.bill_kept`, `law`, `volume_count`, `line_count`, `pushes_iff` |
| `Λ ≥ 0` if the size passes every bound | Settled for this law | `Region.lambda_nonneg` |
| `Λ = 0` if `a` grows as a power of the time at most, and the load thins out | Settled for this law | `Ceiling.lambda_zero`, `no_steady_rate` |
| **A site has a finite capacity, so no field at rest pushes, for good or for a time.** On E8 a push is a used capacity that grows as the square of the distance, with no matter there | On a premise: the field law at each site, with one `Λ` for all sites | `Horizon.no_even_push`, `no_push_below`, `free_is_load` |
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
| The count of volume gives the measured gravity if a load stretches a cell along the radius only. Stretched alike in all directions with that count it bends light by `1.17″` at the sun, and the measured bend is `1.75″` | `LoadedSite.bend_by_tie`; `E8Action.CountedEvents.metric_of_count` |
| Empty space has the factor `1`. A load changes it, by `5.2` at most if each refresh keeps a free service | `Fill.empty_unit`, `load_sets_length`, `stretch_has_top` |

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
| Heavy records that turn into lighter ones speed the spread up once and not for good | `KeptRate.only_once` |
| The spread has three directions in space and three that space does not see | `WaysToGrow.hidden_iff`, `hidden_reached`, `ticks_hidden` |
| A record that keeps its generation at each tick can take only the six hops and the stay. The other 15 ticks change it. No known step mixes hops and stays, so no such record spreads in the hidden directions | `WaysToGrow.label_ticks`, `one_hidden`; `E8Action.StayStep.one_sector_no_stay`, `addressed_iff` |
| What hops with the 24 roots of spacetime, as light, matter and the walk of the particles do, has no hidden spread | `WaysToGrow.matter_stays` |

**Premise:** an address has finitely many contents, and one of them is blank.

| What | Can it grow? | Top | Status |
| --- | --- | --- | --- |
| **The spread in space**, 3 directions | Yes | One hop for each tick, so in proportion to time | Closed (`Ceiling.births_no_faster`) |
| **The hidden spread**, 3 directions | Yes | In proportion to time | Closed for each record that keeps its generation at each tick (`WaysToGrow.label_ticks`, `one_hidden`). Single nodes can do it |
| Totals: nodes, volume, cost, history | Yes, only with the spread | A power of the time | The top is closed (`WaysToGrow.totals`). New matter comes in pairs, by the hop on a link (`PairBirth`), and is paid with phase, so its number has a top (`KeptStep.few_records`) |
| What is read at one address: load, length of a cell, rest phase | For a time | A fixed ratio (`WaysToGrow.reading_top`) | Closed for the length of a cell if each refresh keeps a free service (`Fill.stretch_has_top`), and closed for the common rest phase (`RestScale.never_smaller`, `no_drift`) |
| The cost at one address, if its contents have no top | Yes, in a model of a charge on links with no top (`E8Action.PortWorld`) | A top on that cost | Conditional. It is no stretch and no push, so it does not enter the growth below. The open part is in the [E8Action TODO](../E8Action/TODO.md) |
| How fast the spread goes | It can fall, or rise once | One hop for each tick | A load slows it, by `1/2` at most (`OneLaw.slowing_between`). Events leave it, or speed it up once (`KeptRate.same_kinds`, `only_once`). The amount is a part of the start (`LoadCurve.any_load`) |

**Forced or allowed?** Allowed. A small world that comes back obeys PM (`ClosedStart.small_world`).

**So the answer, for records that move:** E8 grows in one way without end. Things part in space in proportion to time, and a load slows this. The rate times the age is between `2/3` and `1` and the slowing between `0` and `1/2`, for each load (`OneLaw.age_between`, `slowing_between`). The two lie on one curve with no free number (`LoadCurve.one_curve`). This is the prediction of this account. If a tick counts volume, an even stretch is a second way, and it can push (`EvenSky`).

## What the answer rests on

These premises carry the growth of the distances, and each is in SCOPE:

1. **The rule of an event is the same at each place.** At each tick too: a step with a kept bill reads no place in the refresh (`KeptStep.no_slot`), so the phase is kept for heavy records as well.
2. **The state is the one of least phase** (`PairBirth.least_filling`), by selection.
3. **The count of the vacuum is the same at all times.** It fixes the size of an event (`RestScale.event_fixed`).
4. **What parted does not meet again.** Proved for a pair that moves on open E8 (`OpenRoom.parts`). In a finite closed world it comes back (`SilentReturn.returns`).
5. **The field law holds at each site, with one `Λ` for all, and a site has a finite capacity.** Then no field at rest pushes (`Horizon.no_even_push`), and the slowing is not below zero. An even stretch in time is not covered by this (`EvenSky`). A field that changes with time does not change this (`MovingPull.load_now`, for small ripples). A push of the rate `h` would need a site where the law fails within `1/h` of each place (`Horizon.push_radius`). This is the premise that the supernovae test.

## A start condition, not a task

A world that grows starts with a relative step in space. PM permits it and does not force it (`Still.lasting_iff`, `ClosedStart.small_world`). No more geometry of E8 is expected to give it.

## A lead that is not used

A length that counts addresses is not held to the line of a distance. By a numerical count the ticks open six directions at one tick count, so such a length would go as `t²`, with the slowing `−1/2` and the rate times age `2` (`Ceiling.power_slowing`). Nothing says that an observer reads it.

## The six pillars of a sky

**The whole.** Candidate readings. The system is a set of nodes, and its state is their differences. Its Capacity is the spread (`WaysToGrow.only_spread`).

| Requirement | Pillar | Between meetings | In a meeting |
| --- | --- | --- | --- |
| Finiteness | Capacity | Finitely many differences cost less than a bound (`Relative.pair`) | The least cost is 2 (`Splitting.least`) |
| Finiteness | Margin | No reserve is needed with no disturbance (`MinimumMargin.optimalGain`) | Joined nodes are one minimum away from parting (`Splitting.minimum_whole`) |
| Conservation | Map | Each node keeps its step | The sum of the steps is kept. Both are proved for slow records (`PMCosmology.KeptRate.same_kinds`), and are a premise for single ticks |
| Conservation | Protocol | Different steps drift apart, which is `Pillars.decoherence` | The overlap is kept (`Meeting.kept_overlap`) |
| Causality | Governor | A tick is a forward step (`TickCount.forward_one`) | Only an overlap of `-1` lets two join (`Meeting.fuse_iff`) |
| Causality | Toll | One event for each tick | Falling in step costs at least one minimum (`Meeting.in_step_price`) |

## More on nodes that pull

| Result | Where |
| --- | --- |
| A new node is linked at its birth, since it lands on a site with its links. If it is paid inside a region, nothing changes outside | `NewNodes.born_linked`, `paid_inside` |
| A node loads its place by the same amount at rest and in motion. Its field moves with it. The load fixes the pull at the same tick, whatever moved before | `MovingPull.field_moves`, `load_now`, `two_potentials` |
| The pull has no wave of its own. Only the two waves across travel. A pull that travels by itself would be a third | `MovingPull.no_scalar_wave`; `E8Action.LinearGravity.null_waves` |
| Charges of both signs cancel on a closed lattice, so the electric force does not act on the growth of the whole | `E8Action.ResponseLaw.response_source_neutral`, `Pull.even_is_flat` |

## Premises of the sky

| Premise | Used in |
| --- | --- |
| Only differences are states. A step costs its norm | All of account A |
| Light and matter move as free waves by `TickLight` and `ForwardStep.pair`. The price is in the window `cos² ν/3 ≤ g < 1/3` (`E8Action.LightPrice.gives_off`, `ShortestWave.all_held`) | `LinkShift` |
| All nodes start at one place | 5 |
| Nodes pull each other as the inverse square. The static round load of `E8Action.CapacityMetric` has such a potential | `OneLaw` |
| Volume counts events | Account B, and the gravity law of `E8Action` |
| The rule at a site is linear in second differences | `Growth`; `E8Action.FreeFall` |
| The start is alike at every site, or repeats on some large scale. A site has finitely many states | `Alike`, `Region` |
| Energy is phase for each unit of time | `Waves` |
