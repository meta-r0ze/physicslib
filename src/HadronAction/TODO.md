# HadronAction — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises). Prices and rows are in the
[HadronConstants TODO](../HadronConstants/TODO.md).

Built: nucleon, π⁰, π⁺, K⁺, K⁰ (executions, induced wholes, persistence, six pillars, derived
bindings for π and K, refresh inventories). See OVERVIEW.

## Two accounts of a nucleon

This library has two accounts, and no theorem joins them.

* **The book.** Lines, visits, returns and the cone for a refresh (`NucleonInterface`, `NucleonInventory`, `HadronForm`, the pions and the kaons). The rows of HadronConstants read this one.
* **The total.** The terms of one pulse and their strengths (`HeldNucleon` to `SpinRoom`). No row reads it.

| Pillar | In the book, at rest | In the total (`TotalPillars`) |
| --- | --- | --- |
| Protocol | Closed (`coverBinding_coherent`) | **Closed for colour and place** (`HeldNucleon.nucleon_held`, `held_place`). The price of a flip is open |
| Map | Closed for one record at rest. Tolerance and the source of errors are open | **Closed**: a quark that leaves writes on the links, and their bill reads it (`read`) |
| Margin | The place is safe (`slot_pillars`). The surface and its neighbours are open | **Closed as a bound**: `1.47` links at most in the mean, at all times (`few_links`) |
| Toll | One tick at least. The prices of the returns are open | **Closed**: to leave costs one link (`read`) |
| Governor | Closed at rest (gain one) | **Closed**: what the links take the hops have to give (`few_links`) |
| Capacity | Closed given the price of `43` for a tick. Whose work it is, is open | **Closed given the same premise as the row**: a closed whole holds its cone, and this fixes the zero (`room_fixes_zero`, `CommonRate.closes`). The test is a whole that moves |

**For the proton and the neutron all six are there**, given that premise and that the bill of the hops is not negative. The price of a flip is asked for by the Δ and not by them. One test is left: the inertia of the whole has to be its rate at rest.

## All hadrons, pillar by pillar

What holds a whole does not read which kinds its parts are (`AnyBaryon`, `PairPillars`). So most of the work on the nucleon goes over.

| Pillar | p, n | Λ, Σ, Ξ, Ω | Δ, Σ*, Ξ* | Pions | Kaons |
| --- | --- | --- | --- | --- | --- |
| Protocol | Closed | Closed | Closed. They ask for the price of a flip | Closed | Closed |
| Map | Closed | Closed | Closed | Closed | Closed |
| Margin, inside | Closed as a bound | The same | The same | The same, less than one link at the start | The same |
| Margin, ways out with the kinds kept (HadronConstants `WaysOut`) | None | Closed, given both prices | **Open: they do not last**, given both prices | None | None |
| Toll | Closed | Closed | Closed | Closed | Closed |
| Governor | Closed | Closed | Closed | Closed | Closed |
| Capacity | Closed given the premise of the row | The same premise. How the vacuum gives way with an s in it is open | As before | **Open: a pair holds no cone, so its zero is not fixed** | **Open, the same**, and what an s costs |

So three things are left for all of them, and none is of one hadron alone: **the price of a link, the price of a flip, and what an s costs.** The first is a number of the link system ([E8Action](../E8Action/TODO.md)).

* **The steps within a family.** Hops and field give p and n, the Σ and the Ξ. By hand they fail for two others: `0.2` MeV for the step from the Δ with charge two to that with none, where two to three are seen, and `6.2` for the kaons, where `3.93` is seen. The pions have `1.3` for `4.6`.
* **The pion as a turn of the hold.** A small turn is such a pair (`TurnedVacuum`). For waves that are long beside a link the even part of a hop falls away, and a long link has a turn that it keeps (`E8Transitions.EvenFalls`). So a turn of the long waves is cheap. **Next:** do `only_hold` for the turn that a long link keeps, with the price of the lines in it.

## The total of a nucleon

**How wide is a nucleon in links?** By number (`tools/nucleon_scaling.py`), for quarks with no mass and a price `s` for a link, with the zero of the total where no hop and no link cost nothing:

| Price of a link | All three at one place | Rate times size (the rows ask for `4`) | Spin that a quark keeps |
| --- | --- | --- | --- |
| `4.7`, one set of readers | `0.95` | `1.01` | `0.93` |
| `2.0` | `0.52` | `3.3` | `0.84` |
| `1.7` | `0.34` | `3.9` | `0.79` |
| `1.0` | `0.05` | `5.2` | `0.68` |
| `0.5` | `0.004` | `5.7` | `0.58` |

* **So the price `4.7` is not the one of a nucleon.** With it the quarks sit at one place, and this holds for the numbers of `TotalPillars` too (`1.47`, `6.88`). Its six pillars do not depend on the price.
* **If links are far smaller, the price drops out** (`PriceOut.balance`, `any_price`). Then the product is one number of the shape. By number it goes to `6` or so and not to `4`, and only the exchange of colour can change it (`exchange`).

**What fixes the price?** One number `n`, the sets of readers of a triangle, gives the price of each length of a line (`tools/link_price.cpp`). It falls fast and smoothly between `2` and `2.4`:

| `n` | One link | Two links | Rate | Inertia | Size | Rate times size |
| --- | --- | --- | --- | --- | --- | --- |
| `1` | `4.7` | `9.4` | `6.50` | more than `50` | `0.16` | `1.0` |
| `2` | `2.53` | `4.4` | `6.17` | `11.0` | `0.45` | `2.76` |
| `2.1` | `2.21` | `3.9` | `6.01` | `7.2` | `0.57` | `3.45` |
| `2.2` | `1.79` | `3.05` | `5.62` | `3.9` | `0.84` | `4.74` |
| `2.4` | `0.74` | `0.89` | does not settle | | | |

* **Rate and inertia have to be one number for a whole with the common speed.** They meet at `n = 2.13` or so (`PriceOut.meets`, `tools/nucleon_moves.py`). The zero is not chosen to fit, and neither the radius nor the mass of a proton is put in.
* **There the product is `3.83`** (upper waves of a free quark alone, see below). With the pull of the pion cloud on mass and size the radius of the proton comes to `0.774` fm and `g_A` to `1.249`, and the mass times the radius to `3.7`. The rows ask for `4`, and `0.841` and `1.275` are measured. So one total gives both within a tenth.
* **`n` is no whole number, and this is as it should be.** The channels of E8 give `4 k` at a small link (`E8Transitions.ChannelReaders`). Links put together have fewer readers for each length (`E8Action.OddBlock`). So `2.13` says how long a link of the size of a nucleon is, and is no law of a link.
* Left out: the lower waves of a quark, the spin in the hop, and the exact cost of three lines. The inertia is for `12` and `14` places, with an error that goes as one over `N⁴`.

**The lower waves.** They are filled. Three quarks with one place in common and one of each colour are a closed shell, so with the filled waves they are one matrix.

* **A whole moves only a finite part of its vacuum** (`VacuumRoom.finite`, `near`): at most its cost over the gap. This is the Capacity of the whole with its vacuum. It asks for a vacuum that is at rest in its own bill, and for a gap.
* By number (`tools/nucleon_shell.py`) it is far less: one part in a thousand of a wave. So the vacuum stays quiet, and 4 and 6 places give the same.

| `n` | Places | Rate | Size, about a fixed place | Spin that a quark keeps |
| --- | --- | --- | --- | --- |
| `2.1` | 4 | `5.913` | `0.66` | `0.972` |
| `2.1` | 6 | `5.915` | `0.66` | `0.972` |
| `2.2` | 6 | `5.63` | `1.12` | `0.965` |

* **But a quark keeps nearly all of its spin.** With no filled waves it was `0.83` at `n = 2.1`. So `g_A` is about `1.5` here and not `1.25`. The near match of the model with upper waves alone (above) was in part luck.
* The reason: at these prices a wave of the vacuum has nearly all of its bill in the hold, `0.97` in the mean. **This is not from the even part of a hop.** With a hop that keeps the turn a quark keeps `0.96` to `0.99` all the same (`R` in the tool). It is from the price of a long link.
* **Next:** the pairs with no colour leave `0.92` of such a `g_A`, and `0.79` is asked for ([HadronConstants](../HadronConstants/TODO.md)). So links that are short beside the nucleon are the one way left. What is asked for is the join `J`, the slope of the bill (`E8Transitions.JoinSlope`). The inertia with filled waves is not done, so `n` is not fixed here.
* A vacuum with no hold of its own has nearly no gap near rest, so `finite` asks for a quark with some hold.

**The fall of the readers.** `E8Action.ColourFall` brings the eight sets of a small link to the `2.13` here in about 15 steps of three, by a rule of thumb.

The operations of a nucleon are terms of one total and no visits (`SpinRate`). The terms are the walls of each quark, the hop with its write on a link, the price of a link with colour, the triangles of the links, the exchange of colours, and what sees the spins. `tools/three_quarks.py` leaves out the triangles. The zero of the total and the strength of the colour exchange at one place say nothing (`CommonRate`).

1. **The mass from motion.** The zero of the total is free (`CommonRate.any_rate`), so the rate at rest is no mass. The inertia is: `E(P) − E(0)` for a small momentum `P` of the whole. It has no zero and no length in it, if it is taken times the size. The rows ask for `4`. By number (`tools/whole_moves.py`, with no price of a flip) it does not settle on the lattices that were tried. For a link of `4.7` and six and eight places the product is `5.4` and `8.7`, and the inertia `33` and `53`. Find it for the whole lattice, or a bound. Then `zero_from_motion` gives the zero.
2. **Does the whole keep the common speed?** For a link of `4.7` the inertia so far is far more than the rate at rest (`7`), before the zero is moved. Look at `E(P)` for larger `P`. A whole that is one link wide feels the lattice.
3. **The row of the Δ.** The hop with its write sees the spin, with the right signs (`E8Transitions.SpinWrite`). At one link for a tick it can not give `9/2` lines (`SpinRoom.too_small`), and by number it gives `4 · 10⁻⁵` (`tools/spin_contact.py`). The rows with three lines for a flip rest on a premise that has no reason now (SCOPE, "Pair flip pricing"). Their values stay.
4. **Where does a nucleon get its size?** Say what the radius `4ħ/(m_p c)` measures. The three quarks are at one place or a link apart (`tools/three_quarks.py`).

## π⁰ occupied link

- **Aligned reversal and the colour returns.** As a term of the total the pairs add up (`SpinRate.rate_adds`), and no reversal by a visit is asked for. That each colour return counts for itself is not given: they are alternatives of one pair (`ReturnRate.meson`). So the `9` lines of a flip in a meson need another reason.
- **Pion upkeep.** The two cells' upkeep (3.895 per refresh) is each cell's own non-Capacity terms, not
  colour work. Find its owned operations and the preparation of the relative orientation. A colour
  permutation alone preserves the direct embedding obstruction.

## 1. Executions still to build

- **Λ.** Closed, so it uses the cover binding (`coverBinding_coherent`) and the n-line clock
  (`PionExecution.lineExecution`). Which neutron services stay is settled (HadronConstants
  `HadronTemplate.shared_jobs`, `kept_row`). What s needs to keep all its states is `DΔ` ticks, against `43` for a light part (`ParticleAction.QuarkRoutine`). Derive what the whole does because this part is not free to stay.

## 2. Operations still to derive

- **Kaon u→d owner (2026-12-20).** The seven line owners are now split canonically by
  `KaonIndex = Fin χ ⊕ Fin σ`: `Fin χ` is the two colour-singlet constituent lines
  (`lightLine`, `strangeLine`) and `Fin σ` is the s̄ direction-register lines
  (`constituentLines_card`, `registerLines_card`, `kaon_lines_partition`,
  `kaonIndex_card_occupancy = mesonOccupancy 1`). Under u→d only the light constituent line
  changes: the extra closing orientation is one boundary stream at `streamPrice = π` per refresh
  (`kaon_u_to_d_light_only`, `kaon_u_to_d_only_light_line`). The moving s̄ already covers both
  time orientations (`cover_sbar`, `sbar_already_covers_d_extra`), so d's second orientation
  reaches no s̄ register line; the register count is `σ` independently of the light flavor. The
  local price is `π` per extra light d, not the stored ~16.70 m_e slope; no value was changed.
  Open: the shared binding/charge-load/hold/charged-return recheck listed in HadronConstants TODO.
- **s̄ direction-register service word.** State, update, tick and owner of the register on the
  kaon's σ lines (`StrangeCarrier`; see §4).
- **Nucleon items below (parked 2026-12-21, lessons rule).** They need the sub-visit
  operation word (SCOPE): the local operations inside one stationary mode visit
  (`NucleonGross.fractional_visit`, `owner_obstruction`). Work them after that object exists.
- **Neutron content.** No count of ticks gives it (`JointRoutine.nucleon_ticks`, `RestTotal.nucleon_rest`), electricity does not (`ElectricSplit`), and no price of the steps of the clock that counts there and back (`OddQuark.there_and_back`). The extra orientation costs `π`, not `2π`: the boundary step
  (`WallRestPhase.step`) reads position and direction and no spin, so both spin inputs share one phase
  (`ExchangePhase.spin_blind_phase`). Still open: which visit carries it, and the changed gross work or
  saving beyond the fixed cone that produces a net price.
- **Nucleon service assignment.** Determine the u,d phases and the line, tick and
  state update for electric refresh, outlet load, wire flux and repairs. Colour and pair spin are terms of the total and no visits.
- **Held pair.** Identify the two ports, trusted target, disturbance, repair carrier and
  tolerance. A single coherent port cannot hold an absolute orientation.

Zoom-out (2026-12-19): these are record-level operations on the composite's own 43-tick clock
(`OperationalBilling.Cycle`), not D4 channel services, so they do not wait on ParticleSubstrate
"Channel-service ownership". The seven-line χ/σ split is now in place (`KaonIndex`); the
remaining shared object is the occupation/service word of the s̄ direction register (also
`StrangeCarrier` §4).

## 3. The whole

- **Moving whole.** Derive the collective displacement and its read model.
- **Nucleon line decomposition.** Identify the carrier updates inside a priced
  interface visit. Prove their composition gives the recorded rotation and
  their timed prices reproduce the visit. Identify any storage mechanism if
  cone points are serviced on their native slices.
- **Reserve.** Derive the selected intake price and the cheaper alternatives before applying
  `ReserveSelection`, or derive a finite no-spill reserve bound. The 14 reserved lines leave
  headroom; bound nonstationary service debt and unused reserve separately.
- **Footprint to record.** Connect the composite cell counts (`Occupancy`, `NucleonBase`) to a
  record's events (`ClockScale.mass_reading_iff`, E8Action `ModeRecord.tick_forced`). Relate the
  cone bill to the corrected row without duplicate charges.

## 4. Occupation of the substrate counts (from HadronSubstrate)

- **Direction register (`StrangeCarrier`).** State, update, tick and owner. HadronConstants uses
  it for `strangeStep` and its factor 1/2. A register count is not an occupation.
- **Cell budget (`Units`).** Which record the cell budget `line + upkeep` describes, and that the
  record occupies it. The largest allowed line phase does not prove saturation.
- **Occupancy.** The persistence predicate and the cell-placement map behind the minimum room.

These are services on the refresh; see ParticleSubstrate TODO "Registration step word".

## 5. Closure, reference and binding

- **ClosedHold.** Derive the displacement law and the owned surface behind `Closes`.
  Zero incident flux does not identify `Closes` with a sphere.
- **Reference funding and cover reuse (parked 2026-12-21).** Booked as cited readings in
  HadronConstants; their location waits on the sub-visit operation word (SCOPE).
- **Reference funding.** Identify the shared interface visit, its four equivalent claimants
  and the gross payment displaced by their use of the maintained reference.
- **Cover reuse.** Identify the four independent stream traversals in the gross cone
  and show the common marker performs their work, including the mode coupling.
- **Binding overhead.** Derive whether the marker reuses occupied phase or requires
  intake beyond the cone. Identify which wire restorations are separate registered events.

## Uniform-share audit follow-up (2026-12-21)

- `PionExecution.openPairBinding` and `KaonExecution.strangeExchangeBinding` take the numeric
  shares `unitShare` / `halfTurnShare` as couplings without a transitive group proof on the 14
  quark channels. `PionLink` (and `PionMaintenance`) use `unitShare`
  as a mode coupling with no group premise. See `tools/premise_audit.md` §2; no values
  changed.
