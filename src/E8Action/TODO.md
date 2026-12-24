# E8Action — open work

- **Idle carriers of the reference update.** `NativeCarrierProtocol.lookup` moves the carriers of two axes and fixes those of the other two by
  definition. Closure names no axis. One candidate: each carrier goes along its own place (`E8Transitions.OwnRoute.vector_own`). It serves the three axes of space alike and leaves the axis of rest. Find the update that serves all four axes alike. Test whether the two idle axes carry the two transverse
  directions of the next item.

- **The update of a link.** The machine moves carriers through links and keeps the links as controls. Two tries to get the update of the links did not close it.
  `TriangleTime.no_weight`: the triangle action with a sign for time is not a rule that persists, for any weight. `LinkRate`: a link with a rate has a local rule that
  persists for each price `g < 1/2`, and light then goes less than half a hop for each update (`slow`). Derive that a link keeps a rate as a record, and what it costs against
  a triangle. Or find the two transverse waves in what the machine already moves, two carriers together. Lead: the survival weight of the triangles gives real energies
  (`Reconstruction`; numerical: two transverse branches near `|k|`, a little apart off the axes), but its one-tick update is not known to be local.

- **Speed of light and of the fermion.** `ForwardStep`: the massless fermion goes `1/√3` of a hop for each tick. The link rule with a rate cannot follow it (`CarrierPair.link_falls_behind`), and the 24-root action (`D4Dispersion`) has the speed `1` but no local one-tick update.
  Lead: two massless carriers with half of the momentum each. They have two transverse waves and the right speed (`two_transverse`, `pair_cone`). Derive that a link holds such a pair, what keeps the two together, and what tells them from the `β` and `side` records.

- **Loaded transverse mode.** Derive a refresh on gauge links whose field readout transports both transverse polarizations. Test a local occupied service against the unloaded dispersion and identify any hold, exchange or transmission.

- **Real-time Maxwell.** `TimeSign` derives the sign of time, given that the field equation is the rule that moves the field forward. `TriangleTime` shows that on the lattice this reading is not the triangle action with a sign. Derive that reading from the substrate's update (lead: `D4Dispersion`, which gets real-time energies from the D₄ symbol). Connect the lattice-continuum equations (`divSin_smooth_limit_c3`, `continuum_sourced_maxwell_smooth`, `substrate_sourced_variation_identity`) to timed receiver operations and the electric normalization in E8Constants.
- Derive the **Static dipole readout** from charged records and complete the **Infrared Green tail**. The infinite cubic unnormalized-Laplacian Green function is `CubicGreenTail.cubicGreen`, with axis restriction `axisGreen`; `axis_green_tail` proves `n * axisGreen n → 1/(4π)` along `(n,0,0)`. The periodic mean-zero torus Green function `TorusGreenTail.torusGreen` satisfies `torusGreen_sub_cubicGreen_bound : |torusGreen L x - cubicGreen x| ≤ C/L` for `L ≥ 4`, `|x_i| ≤ L/4`; `torus_green_axis_tail`, `torus_green_axis_error_ratio_bound` and `torus_green_axis_scaled_error_tendsto_zero` transfer this through `bulk_tail` along the axis for `r/L → 0` and prove the scaled periodic error vanishes. The substrate's cubic geometry and unit spacing remain hypotheses. Connect static cut flux to timed receiver operations. The electric normalization is tracked in E8Constants.
- Establish the prices and exposures in **Action comparisons**, **Coherent phase and workload** and **Receiver workload**. Identify the occupied branch and vacuum, prove line additivity, and account for packet delivery beyond a phase advance.
- Prove the **Bulk gauge estimates**, **Field limits and polarization**, and **Carrier spectral certificate** in SCOPE. These are extensions beyond the finite statements.
- Gravity: `CountedEvents` reduces equal shares and free relabelling to **Events are counted, not named** (SCOPE). Derive its three readings from the lattice: volume counts events, a volume-keeping shift is a permutation of sites, and that the rule at a site is linear in second differences (`FreeFall` then gives the strong field). Then check the ripple cost on the D4 stencil, and relate `ρ` to the load's mass and to `Depth.gravity`.
