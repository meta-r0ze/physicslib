# E8Action — open work

- **The link system** (folder `Link/`). `LinkPillars` has its six pillars in one table, with what is proved and what is not. The system is one pulse of one total for charges and links (`LinkWorld`, `OnePulse`). Open, in this order:
  1. **Which slots hold the number of a link?** No register is named for it. The charge has none either (`LinkWorld` has states of its own beside the machine). Name the slots, or show that there are none. The charges of E8 are thirds, so a link with a top needs three units or more (`E8Constants.StockCharge.least_units`).
  2. **The price of `n` units.** `q n²/2` is the only even price of second order. Derive it, or its first correction.
  3. **Does the tick of E8 act as this pulse?** The registers have an exchange that acts on a pair and keeps the sum (`RegisterExchange.exchange_realized`), and no program of relabelings gives it (`carrier_exchange`). So it is not a question of what the registers can hold. It is steps 4 and 5 of the table in the [overview](OVERVIEW.md#who-owns-what-two-carriers-links-and-conditions).
  4. **A bound for one link by itself.** `LinkPillars.few_at_all_times` has the bound of all other terms in it, and this grows with the region.
  5. **The rounds and the D₄ action.** The pulse has the cosine of the flux of a triangle. The gauge action has the triangles of D₄ (`GaugeContinuum`), and `GaugePriceScale` has a price of its own. Say how they go together.
  6. **A link as an `AdmittedExecution`**, with the pulse as its step.
  Closed roads: a step in ordered parts, with a forced hop, keeps no bill (`E8Transitions.WhichHop.no_bill`), a small price times a triangle cost cannot keep messages whole (git: `d30e8b61`, `LinkRecord.no_whole_rule`), the triangle action with a sign for time does not persist (`TriangleTime.no_weight`), and single vector carriers have no transverse waves (`E8Transitions.AllAxes.no_transverse`).

- **Light and matter on the twelve silent roots** (`E8Transitions.SilentLight`, `RootHop`, `LinkLadder`). The chain from the clock to two records takes its light from here ([overview](../E8Transitions/OVERVIEW.md#the-chain)). In this order:
  The total is `LinkWorld`: a hop has to write its link, and the pulse keeps the law of Gauss to all orders. The speed of light leaves one of the prices free, the strength `α` (`E8Transitions.OneNumber`). Open:
  1. **Why does one event of the pull take `Z` crossings?** This is what `α = 1/Z` says in the pulse (`E8Transitions.TwoStrengths.as_impedance`). It holds for the pull far away, and not for the price on the links. Each place in the repo puts the two together by the line `e² = 4π α`. A first look at the terms of `Z` found one line-up and no proof: at the own length of a minimal defect the pull of two unit charges is one event for a refresh exactly if `α = 1/Z` (`TwoStrengths.own_length`). There the vacuum yields less, so it is `1.0055` events, and this can not be the reason. No term of `Z` names a distance. So a derivation needs a new fact on the far pull. The value stays as it is.
  2. **A wave with light in it, on many links.** The weight of all steps up together is exact there (`E8Transitions.ManyLinks.exact_weight`). Show that they go up to one state, as an oscillator does, or say what else takes a part.
  3. **Do the prices of the links act in the same pulse as the hops?** `LinkWorld` takes it so. For the reflections no order is fair (`E8Transitions.ClockStep.only_idle`). In order and with small turns a whole-turn slip is rare and not gone.
  4. Very fast charges give off light until they are slower. Say if PM allows this. The record is still there.

- **Compton external states and full polarization vertex.** `Compton.compton_ward` proves the tree-level Ward cancellation for any block `H` with on-shell external vectors and invertible intermediate propagators. Identifying the external substrate spinors and the two independent photon polarizations, and moving beyond the contracted finite-difference vertex to the full polarization tensor, remain open.

- **Reference update on all axes of space.** `NativeCarrierProtocol.lookup` moves the carriers of two axes. The rule that serves the three axes of space alike is `E8Transitions.AllAxes.three_axes`, and the axis of rest cannot move (`rest_stays`). Rebuild the reference protocol on it, with its coupling site.

- **Loaded transverse mode.** In one pulse the speed is settled: light on loaded links slows as a hop does. For one `α` at all loads the number and the flux of a link both have the factor of a hop (`E8Transitions.LoadedSite.links_follow`). This follows in three directions of space, if the bill counts the same for each own volume and own time (`E8Transitions.LoadedSite.together_iff`). Derive this premise from the update of a link. In the reference protocol: Derive a refresh on gauge links whose field readout transports both transverse polarizations. Test a local occupied service against the unloaded dispersion and identify any hold, exchange or transmission.

- **Real-time Maxwell.** `TimeSign` derives the sign of time, given that the field equation is the rule that moves the field forward. `TriangleTime` shows that on the lattice this reading is not the triangle action with a sign. Derive that reading from the substrate's update (lead: `D4Dispersion`, which gets real-time energies from the D₄ symbol). Connect the lattice-continuum equations (`divSin_smooth_limit_c3`, `continuum_sourced_maxwell_smooth`, `substrate_sourced_variation_identity`) to timed receiver operations and the electric normalization in E8Constants.
- Derive the **Static dipole readout** from charged records and complete the **Infrared Green tail**. The infinite cubic unnormalized-Laplacian Green function is `CubicGreenTail.cubicGreen`, with axis restriction `axisGreen`; `axis_green_tail` proves `n * axisGreen n → 1/(4π)` along `(n,0,0)`. The periodic mean-zero torus Green function `TorusGreenTail.torusGreen` satisfies `torusGreen_sub_cubicGreen_bound : |torusGreen L x - cubicGreen x| ≤ C/L` for `L ≥ 4`, `|x_i| ≤ L/4`; `torus_green_axis_tail`, `torus_green_axis_error_ratio_bound` and `torus_green_axis_scaled_error_tendsto_zero` transfer this through `bulk_tail` along the axis for `r/L → 0` and prove the scaled periodic error vanishes. The substrate's cubic geometry and unit spacing remain hypotheses. Connect static cut flux to timed receiver operations. The electric normalization is tracked in E8Constants.
- Establish the prices and exposures in **Action comparisons**, **Coherent phase and workload** and **Receiver workload**. Identify the occupied branch and vacuum, prove line additivity, and account for packet delivery beyond a phase advance.
- Prove the **Bulk gauge estimates**, **Field limits and polarization**, and **Carrier spectral certificate** in SCOPE. These are extensions beyond the finite statements.
- **The field law at a site.** The bill of small changes, carried to each scale by the count `N b³`, makes `√b` and `N √b` add up at rest, for the clock `N` and the length `b` of a site (`E8Transitions.LoadedSite.product`). This is the round solution of General Relativity, as from `CountedEvents`. Open:
  * **What a load takes from a site.** `WeakField.available` has the capacity in use as an argument, and no operation gives it. Name the operation, or say that the reading is a premise.
  * **A load that moves**, for changes that are not small.
  * That the bill of small ripples holds at each scale by the count `N b³`.
  * That the depth is passed on with none lost is a premise. Derive it from the hops.
  * A finite top on the cost at an address closes the list of the ways to grow (`PMCosmology.WaysToGrow.with_top`). The cells of the native machine have it, and links do not yet.
- Gravity: `CountedEvents` reduces equal shares and free relabelling to **Events are counted, not named** (SCOPE). Derive its three readings from the lattice: volume counts events (this asks that a load stretches a cell along the radius only, `E8Transitions.LoadedSite.bend_by_tie`), a volume-keeping shift is a permutation of sites, and that the rule at a site is linear in second differences (`FreeFall` then gives the strong field). Then check the ripple cost on the D4 stencil, and relate `ρ` to the load's mass and to `Depth.gravity`.

## QED matching

- **The exchange of two carriers.** The minus sign follows if each carrier hops by itself (`OwnHops.minus`, SCOPE). Open:
  * **Do kept rates ask for own hops?** For the three rules on three spokes yes (`SpokeRead.rule_test`). Show it for each rule that keeps one carrier for each slot, or find another one that keeps the rates.
  * **Derive own hops from the update.** The list of the terms in `LinkWorld.Move` has one charge for each hop and none that reads a second one. The list is supplied (`DoubleHop.not_one`). In the registers of one bank a root event moves all (`WholeBank`), so say how a hop of one carrier is made there.
  * **The vacuum is full of lower waves** (`E8Transitions.Filling`). With a full slot that blocks, say if any record has a rate of its own in it. If none has, that rule can not be the one of a world with records.
- The sign of a loop. `CarrierStatistics.loop_sign` has it for two carriers. Do it for the filled lower waves in a field.
- **What part of the unit that a hop writes goes off as light?** `E8Transitions.Write` has the split that Gauss makes, one sixth and five sixths. When the speed changes, what goes off is the old field less the new one (`E8Transitions.Following.after`, for weak waves), so it is no fixed part of the unit. For long waves the count is the one of `SuddenLight`. What is left is the contact at short waves.
- The weak operation and the hop on one charged record, in one execution.
- The propagators between the two, and the measure of the products, for long waves. Then hold it against `ParticleTransitions.RadiativeDiagrams.emission`. The contact of two waves of light (`E8Transitions.Emission.same_contact`) enters at second order.
- Derive the full soft summand and its zero-mode treatment for `SoftRegion.soft_cut`.
- Control the massless endpoint and outer momentum region beyond `VertexParam`, and justify the exchange of limits for spectral sums or outer loops.

## Open items named by modules

- Extract the two physical log weights of the contact correction in one scheme (`ContactRunning`).
- Complete the subtracted lattice polarization route: collect the per-root expansions of `PolarizationIngredients` and `PolarizationTaylor` into the lattice integrand's `q²` coefficient and compare with the continuum `coefC`.
- Build the discrete-time walk version of the domain-wall model (`DomainWall`).
- Derive the light mass per generation from the flip off the resonance or a protocol-register term (`ExactZeroMode`).
- Derive the generation class-amplitude pattern and the triality breaking described as a reading in `GenerationLabel`.
- Relate the glue-label states of `GenerationSector` to the single-carrier modes of `GenerationWalls`.
- Determine whether the single-component crossing at a fixed class is physical (`GenerationWalls`).
- Resolve whether the generation-diagonal mass is a composite crossing plus single-wall carrier shift or a flavor-dependent on-site term (`InterWallDiagonal`).
- Derive the carrier amplitudes and the size of the generation-off-diagonal cyclic terms (`LabelInsertion`).
- Determine the step weights between the two projection classes of `ClockRing` and check consistency with `SliceHop.silent_words_eq_orbit`.
- Calibrate the hop rate of `SliceHop` against the inter-wall crossing and the substrate clock.
- Exhibit a unit-speed, twin-free update in the local family of `WalkSpeed`, or show that the constraint cannot be met.
- Establish an accessible preparation or initial-state contract for the clean initial supply (`RecordSupply.clean_supply`, `PersistentBackground`).
- Derive the drift, service schedule and allocation of a multi-line part's orientation record (`PairSubRecord`).
- Sharpen the D₄ zone lower bound in `ZoneBound` to the sharp `16/π²` or intermediate `12/π²` constant.
