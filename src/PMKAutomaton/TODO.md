# PMKAutomaton — open work

## Generations

- Supply the occupied carrier/spin/address intertwiner and the physical conservation contract (`GenerationIndex.no_unique_root_survivor`, `no_full_survivor`).

## Clock placement

- Prove in Lean that no aligned placement exists beyond the ten moved copies (`ClockSymmetry.placementWords`); today this is `tools/clock_slice_alignment.py`.

## Fermion admission

- Admit the interacting on-site coin and the occupied mode. `FixedWalk.fixed_unique` fixes rates and m0 only under reversal, unit speed and leading light isotropy.
- Derive the physical orientation transport and factor-order law (`FixedWalk.same_order_masses_can_differ`).
- Define the scalar-dependent fermion operator, its charge covariance and the mode intertwiner (`LinkCrossing` stops at the common wall space).
- Admit `TypedModes` as the occupied carrier/spin/address sector and connect its light operator to the physical coin and the EP catalogue.

## Execution geometry

- Derive the primitive tick/slot and root-factor execution map for `SubstrateSchedule`; keep sector rates and joint sector/reference bills in PMFermionConstants.
- Admit the coordinate/address intertwiner for the canonical generation chart; decide whether `GenerationOrientation.single_crossing_unequal` is an actual transport before using it as an event.

## Sector pillars

- Capacity: identify the mode's phase demand with an actual per-refresh intake; derive occupied independent lines (`LineCount.sector_needs_lines`).
- Protocol: derive the preparation selecting the occupied rest mode and the instrument turning coherent wall exchange into counted events. Keep the single-wall zero modes.
- Governor: identify physical feedback with the unitary norm reading (`split_update_governor`) or derive another recurrence.
- Toll: derive the primitive-to-tick registration and the mandatory leg services before using alpha per leg as a price.
- Map: admit the colour-record evolution, viable tolerance and correction algebra before applying `ColourMap.no_signal_not_persistent`.
- Survival: admit typed sector survival (`SectorPillars.RealizesGeneric`); derive an isolated-colour failure. Keep the residual fixed (`OccupancyCost.countable_costs_at_residual`).

## Node-machine roadmap

- Relate workload x width >= Delta to an admitted amplitude execution; derive the physical width and price marker maintenance (`RestWorkload.width_average`, `NoGo.mirror43_not_robust`).
- Derive the maintained reflector and its occupied mode (`WallRestPhase.one_spectrum`, `two_wall_spectrum`).
- Derive a kinetic/crossing split, occupied mode and vacuum in the covariant family (`RestReversal.wall_phase`).
- Match receiver fields and requests to an amplitude readout and record contract (`RingReceiver.tick`, `Measurement.born`, `CoherentComparisonRepair.uncompute`); prove registration tolerance.
- Identify register ownership and the complete node execution behind packet-bank accounts (`Components.joint_lift_iff`, `Interface`).
- Derive typed-sector admission, its reference/current contract and event price for decay and renewal.
