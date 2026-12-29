# E8Action — overview of checked results

The single map of what Paper II proves and what later papers can reuse. Open work
is in [`TODO.md`](TODO.md); build instructions are in
[`README.md`](README.md). Canonical sources are under `E8Action/`, imported by
`E8Action.lean`; there are no separate research copies. Theorem names are entry
points, not exhaustive lists. Lean source is the ground truth.

## Phase currency

`OccupancyCost.cost_oneEvent` sets the ledger unit. `ClockScale.mass_reading_iff` forces the duration 1/Δ in that currency for a nonzero unwrapped mode. `MassCurrency.principal_energy_events` needs the selected energy difference in [0,π]. `TwoStreamDispersion.same_born_different_phase` prevents recovering a phase from a probability alone. Independent-line additivity and matching a billed operation to a mode are separate workload questions.

## Clock workload

`ClockRing.least_site_advance` exhibits an extra circuit at fixed endpoint reading. For a phase-only job one forward root is sufficient and minimal. A packet arriving at the right phase may still owe other local work. `ClockSites.lattice_receiver_supply` tests clean arrival on the lattice, outside the phase projection.

## Aligned-root assembly and its boundary

The unitary assembly is now explicit. E8Action supplies the generic factors.
ParticleSubstrate supplies the 24 actual roots and their translations. These results
select no carrier representation, order, on-site generator or physical vacuum.
Use the spin action for Dirac coefficients. The earlier vector-action obstruction
still holds for carrier permutations, but it does not exclude this spin action.

| Question | Checked result | Input or boundary |
| --- | --- | --- |
| One root hop | `RootLinkSymbol.hop`, `periodicHop`, `factor`, `symbol_unitary` | A nilpotent link with projector support gives a Hermitian cubic hop. The rotation fixes the support complement; full normalization is a corollary. Rotation rates remain free. |
| Whole tick | `tick_unitary`, `tick_reverse` | A word, central on-site factor and reversed word give a unitary self-adjoint splitting. Inverse time is not yet physical antiunitary time reversal. |
| Factor order | `word_covariant`, `palindrome_not_permutation_invariant` | Covariance also transforms the ordered word. A palindrome alone does not make the tick invariant under a root permutation. |
| Cubic restriction | `cubic_factor`, `cubic_ordered` | The ordered cubic word gives the existing split. The symmetric tick uses a different finite-step order. |
| Actual aligned roots | ParticleSubstrate `AlignedRootWalk.order_complete`, `same_orbit_iff`, `invariant_rates_iff` | Gplus has three orbits of sizes 6, 6, 12. Invariant rates are three real scalars. |
| Clock alignment | `ClockAlignment`, `AlignedSectors`, `ClockPlaneProjection` | Clock-plane projection and the aligned D4 sector basis. Physical sector selection remains open. |
| Coefficient family | `AlignedWalk.seed_stabilizer`; ParticleSubstrate `AlignedRootWalk.three_seed_formula` | For a supplied unitary carrier representation, three seed matrices determine the family. Each must satisfy its stabilizer commutants, nilpotence and normalization. This is not three unconstrained matrices. |
| Vector-action obstruction and resolution | ParticleAction `WalkCovariance.no_fixed_root_clifford`; `WalkSpinTransport.fixed_root_resolved` | The old vector permutation still fails. The spacetime spin lift of that internal reflection is scalar, so it commutes with every link. |
| Pin reflection | `PinAction.reflection_unitary`, `fixes_beta`, `reflects_alpha` | Ordinary conjugation uses beta*gamma*alpha(n), the chirality-corrected graded Pin reflection. Matrices and orientation come from the existing Hamiltonian. |
| Clock-group lift | ParticleSubstrate `AlignedSpinLift.generator_implements`, `reversal_implements`, `exists_implementer`, `projective_mul` | All seven positive Weyl generators and the reversing word have unitary spin implementers. Their group relations hold up to a scalar unit phase. This is a pullback of the spacetime action, not a faithful Pin(8) construction. |
| Complete coefficient parameters | `SpinRootFamily.fromSeeds`, `full_family`, `seed_parameters_injective` | Three two-wall seed matrices, each fixed by its actual spin stabilizer and subject to nilpotence and projector support. Transport constructs every member and recovery proves completeness. |
| Full line-stabilizer constraint | `ReversalCompatible`, `full_clock_covariance`, `full_clock_spin_covariance`, `reversal_seed_classification`, `reversal_rates` | Add 24 linear reversal equations. Forward and backward scalar rates agree; the silent rate stays free. `wallFamily_reversal` proves this subfamily is nonempty. |
| Native amplitude transport | ParticleAction `WalkSpinTransport.carrierLift_unitary`, `carrierLift_intertwining` | The existing odd-carrier isometry transports the spin action, with identity on its complement. This is not equality to a classical label permutation. |
| Whole family and its rest matrix | `RootLinkSymbol.symbol_unitary`, `rest_formula`; `SpinRootFamily.rest_matrix`, `symbol_reverse` | Every projector-supported member is unitary. Its rest matrix is the explicit palindromic product of identity-completed cubic rotations and the supplied on-site path. General seeds need not share a rest involution. |
| Explicit nonempty member | `SpinRootFamily.wallFamily`, `wall_rest`, `rate_sum` | The existing two-wall multiplicity admits a common transfer link. With identity on-site factor its rest rotation angle is t*(6*aF+6*aB+12*aS). This is a member, not a selected particle or Dirac kinetic law. |
| Spin rotation and tick return | ParticleAction `WalkSpinTransport.vector_rotation_word`, `spin_rotation_word`, `spin_rotation_twice`; `SpinRootFamily.wall_zero_rates` | The specified rotation loop closes on vectors and gives minus identity on spinors. Twice gives plus identity. No theorem maps that loop to 43 ticks; zero-rate ticks disprove a universal doubled-period rule. |
| Generation | ParticleSubstrate `AlignedRootWalk.walk_preserves_generation` | Every factor and the on-site coin preserve the actual glue-key projectors on an even periodic root lattice. |
| Equal sector spectra | `AlignedRootWalk.unitary_sector_intertwiner`, `homogeneous_sector_charpoly` | Common homogeneous links, coin, rates and periodic domain give unitary-equivalent sectors. Different boundary or reference restrictions are outside this theorem. |
| Limits of a one-hop step | `OneHop.ends_right`, `generator_square`, `equal_strengths`, `no_six_neighbours`, `speed_le`, `diagonal_speed` | A differentiable family of unitary one-hop steps from the identity has a generator whose end squares to zero. So a Wilson term must be as strong as the speed on an axis, and with six neighbours and the stay there is none. A speed in all directions is at most `1/√3` of a hop on the diagonal line. |
| Twin in one dimension | `TwinSheets.sheet_kept`, `twin_on_sheet`, `two_sheets` | The twin is a second sheet of places and not a second species. A step that stays joins the sheets. |
| Step of the six forward ticks | `ForwardStep.clifford_forced`, `walk_unitary`, `walk_wave`, `unique`, `coin_trivial` | Unitarity gives the Clifford algebra. With the symmetry of space the step is fixed up to two signs, and `cos ω` is the mean of the three cosines. One massless wave, no mass in one sector. |
| Its mass | `ForwardStep.pair_unitary`, `pair_wave`, `pair_rises`, `parity` | A bridge of angle `μ` between a sector and its mirror gives `cos ω = cos μ · mean`. The curvature is positive. The bridge and `μ` are supplied. |
| A stay as the mass | `StayStep.mirror_forced`, `stay_wave`, `stay_share`, `addressed_iff`, `wall_hop_half` | A tick that stays and changes the sector makes the second sector the mirror, with the same wave. If each part moves an address, it is unitary only if two stays and two hops have the same address. On E8 they do not (ParticleSubstrate `ForwardTicks.only_hops_return`). The wall hop takes one half of the states only. |
| Light, its price and its source | `TickLight.same_cone`, `below_slow`, `above_runs`, `cost_wave`, `goes`, `frame_blind`, `cost_gauss`, `hop_gauss`, `rest`, `slope_divergence`, `lap_six`, `slice_falls_behind` | A phase and a rate on each link that matter hops, with the cost of the squares. Below the price `1/3` light is slower than matter without mass, and from `1/3` on the shortest wave runs away. At `1/3` light has exactly the cone of matter, for small phases. A hop of a charge takes it off the rate of its link: the law of Gauss is kept at each place and wavelength, and the field at rest is that of Coulomb |
| The price of light from what persists | `LightPrice.no_room`, `never`, `gives_off`, `window`, `one_price`, `stays`, `local_start` | The phase of a wave of matter is an angle between unit vectors, so by the triangle inequality matter can not give off light at the price `1/3`, at any speed. Below `cos² μ / 3` matter with the rest phase `μ` can. So the price is from `cos² μ / 3` up to `1/3`, without `1/3` itself (next row) |
| The shortest wave, and the end `1/3` | `ShortestWave.go_corner`, `bounded_iff`, `corner_form`, `loop_runs`, `walk_adds`, `on_sheet`, `share_fades`, `share_runs`, `all_held`, `squares_held`, `inside`, `inside_strict`, `alone`, `crossing` | **At `1/3` exactly small phases do not stay bounded on a closed world.** The shortest wave grows by equal steps, at no kept energy. One closed square of flux without charge starts it, and so does one hop of a charge. The pushes of all hops along one axis have the same sign. Its share at a place is `1/L³`, so on an endless lattice a local start shows none of it. **For `cos² μ / 3 ≤ g < 1/3` the rate and the squares of each field with no charge stay bounded on each closed world, and no free wave of matter can give off one wave of light.** This is for small phases. It is not a bound with a charge that moves, and not a proof that a charge gives off nothing. With the cosine of the phase small fields stop growing, by number and not by proof |
| Matter and its links in one step: what is forced | `JointStep.walk_loses`, `flux_frame`, `forced`, `opposite`, `all_orthogonal`, `coin_and_shift`, `enough_room`, `sixfold`, `no_copy`, `record_breaks` | **`ForwardStep.walk` does not keep the norm with a field.** With one phase `−1` a state of norm `1` goes to `(21 + √3)/18`. One square with a phase for each two axes forces the six hops to be orthogonal: a unitary at the place, then a hop that reads the direction. This needs six dimensions, and a multiple of six if the axes are alike. `Spin` has four, the two walls eight. A record on the link does not mend it: two histories with one law of Gauss end alike by one way only |
| Matter and its links in one step: one that works | `JointStep.joint_norm`, `joint_back`, `joint_gauss`, `joint_runs`, `carries`, `carries_mass`, `sector_first`, `sector_second`, `kick_leaves`, `idle`, `three_ways`, `dressed_keeps`, `axis_keeps` | If the node holds the direction, there is a step with exact norm, way back and law of Gauss, one hop for each tick. **The free waves of the walk, with `cos ω = cos μ · mean`, are a part of it,** by a map that reads the momentum. Phases that stay keep this part, and a change of the phases does not. The spin only looks on. The step is not unique, and the direction is not derived. So nothing is replaced |
| A record at one place, and what a kick takes from matter | `Circulation.flow_turns`, `square_held`, `flux_ends`, `no_current`, `no_exchange`, `rate_floor`, `square_iff`, `pulse_no_flow`, `pull_has_floor`, `leak`, `rest_keeps`, `leaks`, `kept_needs_six`, `rest_held`, `light_held` | **On the ways of a node a closed flow of a carrier is held at the rest phase `μ`**, the smallest on the four places of a square. It is not bound, it does not move, and flux through it ends it. No given field takes a rate below `μ`. By number two flows of opposite charge bind to first order in the coupling. Flows are held exactly if `e = o`, which the exact waves of the walk ask for and the pulse of E8 does not have. A kick takes a known share of a moving wave to such flows, and nothing from a wave at rest. Premises: those of `PortCoin`, and given phases on the links |
| What a charge must hold | `PortRegister.met`, `met_law`, `only_six`, `field_blind`, `levels`, `machine_levels`, `one_pair`, `record_forces`, `amplitude_levels`, `arrival_read` | **Six histories end at one place with one state of all links and one law of Gauss.** So a charge holds six levels next to them, and an amplitude has six orthogonal dimensions. The way can be read from the register after the hop. The field does not tell it |
| Where it could be | `PortRegister.ends`, `swap_ends`, `link_gate`, `dart`, `port_carrier`, `ports_fit` | A place and a way are one end of a link. The hop takes the charge to the other end and changes the number of this link by one. The six ways are six of the eight vector addresses of a channel. No rule puts a charge there |
| Dimensions | `PortRegister.counts`, `part_square`, `part_rank`; `PortCoin.carries_mass_slim` | Each part of the free walk has the rank two. The step with mass needs `48` dimensions and not `96` |
| The unitary on the six ways | `PortCoin.by_symmetry`, `by_cube`, `by_all`, `unitary_iff`, `involution_iff`, `mixes_iff`, `two_mixers`, `grover_only`, `angles`, `axis_kept` | **The slice reflections leave three phases, so two angles.** Of the involutions two mix the axes. Only a full exchange of the six ways would leave `grover` alone, and E8 has none. Nothing in PM that was found asks for mixing |
| What the roots supply | `PortCoin.words_do_not_mix`, `gram_is_reflections`, `pulse`, `pulse_never_grover`, `pulse_quarter` | Single reflections in turn do not mix. All six at one price mix, and never give `grover` |
| Mass, waves and spin of a coin | `PortCoin.phase_is_mass`, `sector_wave`, `other_waves`, `not_round`, `spin_turns`, `spin_square` | **The mass `μ` of the walk is an angle of the coin.** The other mixer has a cone that is not round. A hop can turn the spin, by an angle that is free, and twelve dimensions are enough for this |
| A link with a top | `FiniteLink.gate_back`, `gate_law`, `only_completion`, `edge_alone`, `stores_iff`, `hop_takes_unit`, `one_unit` | The hop on the numbers `−B … B` has one completion that keeps Gauss. A number is the same as units at the two ends, and a hop takes one along. One unit on a link is the least. `B` is not derived |
| Units of the links as charge, a model | `UnitStock.surplus`, `closed_neutral`, `pair_made`, `shares`, `counts`, `neutral_extends`, `charged_extends`, `ways` | What a place holds above its part is what Gauss reads. A hop and the birth of a pair are then one act. This is not the electric charge of E8 (`E8Constants.StockCharge.no_surplus`) |
| The square on finite links | `UnitStock.reverse_gauss`, `reverse_back`, `squares_turn`, `even_stuck`, `reads_four`, `need_order`, `apart_commute`, `no_shift`, `cut_step` | An act of the field alone. It has to read four links, and squares with a common link need an order |
| The least change of the field, and of a hop | `FieldMoves.goes_round`, `least_is_ring`, `square_least`, `triangle_least`, `square_only`, `two_phases`, `must_write`, `one_write` | A square on the three axes, a triangle on the slice of D₄. One angle is left. A hop must write, and its own link is the least |
| One rule for the square and the hop | `FieldMoves.square_is_kept`, `hop_is_kept`, `all_even` | All parties go over if Gauss reads the same afterwards |
| What routing can do | `SlotMoves.tick_even`, `two_even`, `square_not_even`, `carried_not_even`, `stream_breaks`, `stream_turn` | No routing of full and empty slots, and no chain of rules for two slots, turns a square or lets a charge hop only where there is a unit |
| One charge on links with no top, a model | `PortWorld.straight_grows`, `straight_law`, `range_leaks`, `governor_reads_norm`, `cut_goes`, `cut_returns` | It obeys PM's three requirements and Gauss, and its cost passes each bound with nothing that spreads |
| Six reflections and dynamical links | `PulseBalance.no_balance`, `filled_floor`; `tools/pulse_balance.py` | Pulse, current, electric price, square price, in that chosen order. The inverse undoes them in reverse. Uniform flux can make a single step add arbitrarily much electric work even after the squares. |
| **Which steps keep a bill** | `OnePulse.forced_or_kept`, `pulse_keeps`, `field_refuses`, `at_rest`, `hop_is_odd`, `two_hops_pay`; `tools/one_pulse.py` | A step that must hop each tick has no kept bill if light goes over to a pair. Turn, hop and prices as one pulse of one total keep it exactly, and the field can refuse. It has matter with a mass, and light goes over to a pair, by number. It costs the strict limit of one hop per tick |
| Its cost | `PortPrice.hop_bill`, `straight_price`, `no_finite_range`, `nothing_pays`, `far_history`, `record_fails`; `tools/flux_walk.py` | With a coin that does not read the links no finite range is kept, but for the bounce. The mean is open for coins that mix |
| What of it lasts | `PortRecord.straight_keeps_nothing`, `bounce_holds`, `price_holds`, `far_moments`, `charged_clock` | The straight coin keeps no share of a state, the bounce keeps each |
| Links with a top, a model | `FiniteWorld.not_all_ways`, `turn_returns`, `must_turn`, `tick_norm`, `both_back`, `agrees_amplitude`, `as_units` | A charge hops in each tick, keeps Gauss and a finite range, if a shut way turns it |
| Steps of nodes that meet | `Exchange.words_straight`, `meets_asks`, `two_alone`, `sum_kept`, `exchange_is_hop`, `shares`; `tools/exchange_levels.py` | Fixed roots never look, a meeting does. Three messages exchange a step with the sum kept |
| The three parts of the numbers on the links | `FluxParts.parts`, `rings_iff`, `even_iff`, `three_left`, `two_places` | Gauss fixes the slope, the squares reach the rounds, and **one number for each axis is left**. The three totals say it. Only hops change it |
| Its price | `FluxParts.least_price`, `least_reached`, `whole_price`, `price_shift` | A total `N` costs at least `N²` over the number of places, and in whole numbers at least `N`. A density costs in proportion to the world |
| What it is not | `FluxParts.not_a_slope`, `light_blind`, `no_direction`, `alike_in_square` | It is no slope of a load, light does not see it, and it has a direction. Only a mean square can be alike in all directions |
| The unit of the rate, and the codebook of a link | `WholeRate.carry_gauss`, `loop_gauss`, `kept`, `gains`, `few`, `rest_far`, `unit_of`, `unit_bounds`, `weight` | The partner of a link phase is a whole number. A hop changes it by one, so the rate comes in units of `q`, and Gauss holds in whole numbers. Two charges at rest fix the unit by the coupling: `q = 4πα/√3`, near `0.0529`. It is `α` and no new number |
| Payload charge | ParticleAction `WalkCharge.charge_blocks`, `free_links`, `wall_charge_iff` | Charge is the canonical rational channel charge. Both directed links commute exactly when every nonzero link joins equal charges. |
| Charged link counterexample | ParticleAction `WalkCharge.charged_entry_obstruction` | A lone neutrino/electron matrix entry violates the charge commutator. No compensating charged boson state is added here. |
| Root Fourier symbol | `AlignedRootWalk.hop_plane`, `step_plane` | A supplied lattice character gives chi(r)c + chi(-r)c-adjoint, then its completed cubic rotation. A physical clock-slice reduction remains open. |
| Rest matrix | `AlignedRestPhase.rest_symbol_for_coin`, `detuned_rest_eigenphase` | In the Clifford-symbol family, symmetric beta compensation leaves the supplied central evolution exactly. At detuning delta its rest energies are the existing signed Hamiltonian branches. |
| Relative rest phase | `relative_eigenphase`, `line_phase_bound` | The principal magnitude is arccos(cos(t(E-Evac))). Its period sum is at most pi*Delta. The physical Evac and excitation sector remain inputs. |
| Classical half-gap | `half_gap_decomposition`, `half_gap_error`, `half_gap_match` | Separate phase wrapping, parameter mismatch and the existing Kac error. Coherent Born counts stay separate. |

For the wall coin the rest eigenphases are exp(-i*t*wallRate*E), with
E = 0, +1 or -1. For the detuned central Hamiltonian they are exp(-i*t*E),
with signed rest branches +/-g(delta) and +/-(g(delta)+1). The wall rate is
not detuning. The on-site compensation is an explicit family choice, not a
selected generator. The spin-covariant family now has an exact matrix dispersion. It does not
select a scalar rest angle. Full fixed-tick Closure covariance still needs
a compatible factor order and on-site path. A general Dirac tangent and a
physical vacuum sector do not follow from these family constraints.

## Amplitude walk and the rest-phase bridge

The substrate walk uses complex amplitudes. The receiver ring describes node
processing, registrations and decay interfaces. A supplied receiver firing
pattern is not the substrate generator. The following links reuse existing
operators; they add no physical generator, species law or measured input.

| Layer | State / operator | Checked result | Input or limit |
| --- | --- | --- | --- |
| Local axis factor | `X × Fin 4` amplitudes; `cos tau I + i sin tau N_j` | `LocalUnitary.step_unitary`, `step_local`, `coefficient_relations` | Supplied permutation, direction and tick size. |
| Full split | `X × (Fin 4 ⊕ Fin 4)`; on-site coin times three axis factors | `SplitUpdate.update_unitary`, `update_population`, `update_local` | On-site unitary is an input. |
| On-site wall algebra | `Sites`; `beta8`, `wall`, hop symbols | `WallCoin.beta8_square`, `direction_square`, `wallCoin_unitary`, `wallCoin_fixes_kernel` | No ordering or tick chosen. |
| Root tick | Aligned-root word around the on-site factor | ParticleSubstrate `RootTick.root_tick_exp` | Equals `exp(-iτH)` up to `Cτ²`, uniform in momentum. |
| Confined carrier | Open cube, 27 sites times eight components | `ConfinedWalk.cube_axisStep_unitary`, `ConfinedCarrier.twoSlice_hermitian` | Full 216-dimensional spectrum still needs its numerical certificate. |
| Chirality flip | Wilson part `-(r/2) beta`; kinetic part preserves chirality | `CarrierFlip.hop_split`, `keep_commutes`, `flip_anticommutes` | Neither r nor an attempt rate is a derived species table. |
| Two-wall rest branches | `WallDispersion.Hy`, with detuning delta and link y | `two_dirac_particles`, `branch_gap_squares` | Spectrum is explicit for supplied inputs. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | ParticleSubstrate `TypedModes.onSites`, `liftInternal`; E8Action `SectorObservation`, `RegisterHamiltonian`. | |
| Aligned-root weights | Six forward, six backward, twelve silent spacetime roots | ParticleSubstrate `ClockTickWeights.forward_one_orbit`, `backward_one_orbit`; `ClockAlignment` | The weighted root word is the tick (`RootTick`). |
| Euclidean measure and transfer gaps | Link configurations / distinction-substrate histories | `LatticeGibbs.gibbs_isProbability`; `MassGap.SlabGap.slab_gap_explicit` | Not the free fermion walk or its particle spectrum. |

| Rest-phase question | Exact statement | Lean entry point / limit |
| --- | --- | --- |
| Restored two-stream algebra | `cos E = cos(x/2) cos k`; characteristic roots `exp(i x/2) exp(±i E)` | `TwoStreamDispersion.M_trace`, `M_det`, `M_eigenvalue_plus`, `M_eigenvalue_minus`. Restored from the retired ParticleAction algebra, upstream. |
| Same local coin | `compare(phase x) = exp(i x/2) rotation(flip,-x/2)` | `encounter_rotation`. This is not an identification with the full eight-component split. |
| Centred rest phase | `E0 = arccos(cos theta)`; `E0 = theta` on `[0,pi]` | `rest_phase_eq`, `rest_dispersion`; on the old half-range, `rest_from_amplitude` gives `E0=arcsin(a)`. The scalar phase is removed explicitly. |
| Principal maximum | `43 E0 ≤ pi*43 = capacityTerm baseline`, with equality at theta = pi | `principal_period_max`. A phase-branch bound, not a Hamiltonian energy ceiling. |
| Old restricted maximum | For x in `[0,pi]`, theta = x/2 gives half that maximum | `old_period_max`. The restriction is not selected by unitarity. |
| Born flip readout | `Pflip = sin(theta)^2`; `Pflip/theta -> 0` | `born_flip`, `born_ratio_zero`, `same_born_different_phase`. A flip magnitude does not select the full phase branch. |
| Amplitude error | `abs(theta - sin theta) ≤ abs(theta)^3/6` | `amplitude_error`. |
| Existing lazy transfer | `exp(-H) = T(p)^2`; original-tick generator `r I-r P`, with `r=-log(1-2p)/2` | `RootTransferPhase.heat_matches`; `RestPhaseBridge.tick_generator_split`, `frame_phase`, `original_tick_encounter`. Uncentred energies are 0 and 2r; centred energies are ±r. |
| Classical occupancy | Mean cost of the integer zero/one-event footprints is p; N-step expected reversals are Np | `mean_event_cost`, `classical_flip_weight`, `classical_turns`. No fractional event field or residual is introduced. |
| Classical Kac limit | `0 ≤ N r-N p ≤ N*2p^2/(1-2p)` for `0 ≤ p < 1/2`; `r/p -> 1` | `frame_kac_error`, `classical_kac_ratio`. This is the lazy-transfer/centred-phase link, not a Born-history identity. |
| Exact conserved energy | At each fixed momentum, the exact exponential preserves the Wilson Hamiltonian quadratic form | `exact_generator_commutes`, `exact_energy_conserved`. Not a conservation claim for the same Hamiltonian under a finite split tick. |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | ParticleSubstrate `TypedModes.onSites`, `liftInternal`; E8Action `SectorObservation`, `RegisterHamiltonian`. |
| Electron unit | A nonzero reference divided by itself is one | `unit_normalization`; `SignedSpectrum.origin_charpoly` gives the fixed undetuned origin energies 0 and ±1, so its positive reference gap is 1. This does not identify the electron sector. Free detuning has arbitrarily small positive gaps and no finite ceiling (`arbitrarily_small_positive_gap`, `unbounded_detuning_gap`). |

No existing theorem identifies all of the two-stream block, the full aligned
D4 walk, the physical charge/generation sectors, and the occupancy ledger.
The additive 43-times phase sums a per-tick branch; it is not the re-folded
phase of the whole-period operator. The classical bridge above is proved for
the unwrapped rate. The coherent Born-turn replacement is
false in that block. The lowest vacuum-relative sector energy must still be
matched to the stated centering and physical time unit. No new premise fills
that gap. Node admittance ratios (`NodeAmplitude`) do not fix Hamiltonian-rate
ratios without their event-duration/update link. `OtherWallStationary.selected_flip`
constrains the wire detuning from supplied links and its stationary-state
selection; it is not by itself a physical species law for the amplitude walk.

## Physical generator: admission and selection boundary

`GeneratorConstraints` is an algebraic envelope. It is not a selected native
update. It keeps the tower direction: E8Action imports no E8Constants,
ParticleSubstrate transport or ParticleAction geometry. The downstream
`GeneratorConstraintBoundary` certifies the existing aligned roots and key
readout for this interface. It does not supply a physical symmetry frame.

| Parameter or constraint | Explicit form | What is supplied or proved |
| --- | --- | --- |
| Region and roots | Finite positions x in the E8 lattice; allowed root set R; one on-site slot | Positions are injective and roots have norm two. The aligned adapter certifies 24 roots: six forward, six backward, twelve silent. A physical finite region remains supplied. |
| Breaker relation k | Clock, reference, neither | The adapter reads keys (0,1), (1,0), (1,1), respectively, from the existing clock and reference. These are not native carrier-class indices. |
| Configuration features b | Certified invariantData(x,y) | The caller supplies the features and proves invariance under the site action. Calling arbitrary data invariant is not enough. No complete native feature set is derived. |
| Coefficients A | A(k,b,None) and A(k,b,Some r), each a matrix on the supplied finite spin/payload space | This is the explicit root-kernel parametrization. Unused parameter values do not count as different generators. On-site delta*beta is a possible component, not a forced complete form. |
| Locality and generation | Entries only on-site or across R; roots keep the sector | `assembled_local`, `assembled_preserves_sector`, `split_supported`; the aligned adapter proves full glue-key preservation. No primitive request schedule is inserted. |
| Hermiticity | H-adjoint = H for H = assemble A | Required by `Admissible`; every admitted H has the existing exact unitary transport (`exact_transport_unitary`); sector projectors and commuting observables remain conserved (`exact_sector_conserved`, `exact_transport_commutes`). This does not prove a finite split tick equals exp(i*t*H). |
| Charge | Q*H = H*Q | Q and the proof remain explicit. For wall links, both directed payload commutators remain the criterion (`WallExchange.payload_symmetry_iff`). |
| Closure covariance | rho(g)*H = H*rho(g) | The caller supplies a unitary group representation compatible with a root-neighbourhood-preserving site action. Sector and feature invariance are certified fields. The physical spin/payload representation is not selected. |

At fixed breaker relations the three coefficient arrays may differ. Closure
can restrict their matrices through rho, but the joint fixed-ray stabilizer
does not permute the three generation keys (ParticleAction `reference_ray_fixes_generations`).
No theorem supplies the amplitudes, their relative sizes or an ordering.
The homogeneous matrix conditions admit zero and real rescaling
(`zero_admissible`, `scale_admissible`). A nonzero current, required occupied
workload or fixed hopping normalization must be derived or supplied separately.
This is not a proof that a zero generator is a physical particle or vacuum.
The root kernel is not yet a Hamiltonian on an identified spatial slice.
The aligned clock-coordinate to evolution-step map remains a construction
obligation; the matrix transport parameter is not a second physical clock.

| Existing selection result | Its actual input | What can be concluded |
| --- | --- | --- |
| `Main.hermitian_action_response` | H, normalized state and response time | A constructed unitary response and its error bound, not selection of H. |
| `CoherentAction`, `EffectiveAction` | Separate phase and attenuation cost | At fixed supplied cost every phase has the same attenuation (`GeneratorSelection.fixed_cost_phase_tie`). This is not a proof that a full generator cost is phase independent. |
| `Selection.selection_principle` | Finite history family, common hazard and asymptotic action rates | Concentration on supplied minimum-rate histories; no candidate generator or action-rate map is invented. |
| `LawSelection` | Positive label law and its average/worst log cost | Uniform label sampling. It does not fix an attempt frequency, pulse duration or detuning. |
| `CompletionSelection` | A visible update, admitted completions and a positive invisible displacement price | Identity on the invisible complement. The visible generator is still supplied. |
| Native flip implementations and offset selection | `ClassBlindFlip`, `SplitClassBlindFlip`, `PersistenceSelections.offset_price_pos` | Implement a specified flip and compare implementations under the stated price. They do not select its physical amplitude or duration. |
| Wire resonance | `OtherWallStationary.selected_flip`, supplied directed links | Constrains delta cubed to minus their product. It does not select those links or the aligned walk generator. |
| `SelectionSymmetry.unique_minimizer_fixed` | A cost and a transformation preserving it | A unique minimizer must be fixed. If a generator cost is scale invariant, a nonzero H has an admitted tied 2H (`scale_invariant_tie`); a unique minimum must be zero (`scale_invariant_unique_zero`). Physical scale invariance has not been proved. |
| Existing classical turn account | Supplied opportunity counts N_k and transfer probabilities p_k | `turnCost_formula`: cost = sum N_k*p_k. With all N_k positive, `most_persistent_iff_zero` and `unique_classical_minimum` select p=0 on 0<=p<1/2. |
| Zero-workload sectors in that account | Supplied N_k=0 | The minimum permits any p_k in that coordinate; its whole interval is unpriced (`cheapest_profile`, `unpriced_slot`). This is a cost-projection tie, not a derived physical generation symmetry. |
| Strictly positive classical attempts | All N_k>0 and 0<p_k<1/2 | No minimum: halving p lowers cost (`positive_no_minimum`). A continuous parameter alone does not imply a tie. |

No cost functional on the full physically admitted root-generator class is
defined by these results. Minimizing a state energy at fixed H is a different
problem from selecting H by operational action. Thus neither a unique physical minimizer nor a
physical tied family has been established. Unitarity does not make required
operational work free. The classical zero minimum only shows what happens
when no required work excludes the zero-turn profile.

For the existing lazy two-stream family, let r_k=-log(1-2*p_k)/2.
The original-tick generator is r_k*I-r_k*P. Its centred flip coefficient is
-r_k; the two-tick `NativeDetuning` coefficient is -2*r_k. The principal
centred rest phase per tick is arccos(cos(r_k)); its additive period reading
is Delta times that value. The unwrapped reading is Delta*r_k.

| Sector relation | Aligned key | Turn parameter left free | Conditional two-stream period phase |
| --- | --- | --- | --- |
| Clock | (0,1) | p_clock, hence r_clock | Delta*arccos(cos(r_clock)) |
| Reference | (1,0) | p_reference, hence r_reference | Delta*arccos(cos(r_reference)) |
| Neither | (1,1) | p_neither, hence r_neither | Delta*arccos(cos(r_neither)) |

These formulas do not identify the assembled aligned-root spectrum. For a
supplied finite Hermitian H its phases are exp(i*t*lambda_j(H)); the physical
rest subspace and vacuum reference still need identification. No ordering of
the three sectors follows. In the classical zero-turn diagnostic all three
r_k vanish (`zero_profile_angles`). A zero local turn coupling does not remove
any independently fixed kinetic transport. This is not an electron or vacuum
identification.

Missing selection input, not assumed: **a derived operational-action rate for
each admitted native execution at fixed required workload and tick calibration**.
Construct the executions, their required primitive work and their action map
to remove this input. The symmetry/frame and nontrivial configuration admission
are also construction obligations. No theorem assumes a missing physical
cost identification, so no new SCOPE premise is added. Paper II's
`2_entropic_action.tex` likewise treats events, c, K, f and measure as application
inputs; its roles are not a substitute for that construction.

## Scope

E8Action supplies operator spectra and rest-energy branches. It identifies no physical particle sector. `E8Substrate.OccupancyCost.cost` remains the event ledger; its expected classical reading is linked below, with the energy reference and model stated.

- `EventAccounting.eventWeight` totals a supplied finite law. `uniform_eventWeight`
  gives the substrate probability at uniform sampling. `binaryPMF` is the two-outcome law.
- `TollAmplitude.weightedFlagCost` adds the floor and weighted flags.
  `DiagonalReadout.diagonalPhaseFlagCost` specializes it to diagonal phases.
  The amplitude and survival use `EffectiveAction.attenuationWeight` and `Gibbs.weight`.

- `ReferenceSelection.readPair_run` projects each native port pair onto the live/record stream at every tick. `native_reference_forever` gives exact maintenance on a moving homogeneous lattice routing when the indicated record bank is uniform. Physical bank allocation is tracked in the [transport review](../ParticleSubstrate/TODO.md).
- `PolarizationContact.finite_routing_cancel` gives exact longitudinal cancellation on a finite grid when the probe shift permutes grid points, the vertex and propagator respect wrapping, and denominators are nonzero.
- `FinitePolarization` constructs the full coordinate momentum torus `Fin 4 → ZMod N` for every nonzero `N`, using the D₄ symbol, line-averaged current and contact vertex. Integer winding identities prove the propagator and vertex wrap laws (`symbol_wrap`, `leg_wrap`). Adding a positive momentum-independent regulator to both inverse propagators preserves the Ward cancellation with every grid point retained (`finite_cancel`). Removing that regulator after the full longitudinal sum gives zero (`zero_regulator_limit`). The construction uses the periodic coordinate torus. Physical volume normalization and the transverse-continuum comparison remain open.
- `FinitePolarizationTensor` constructs the full real response matrix of the supplied scalar-link bubble-minus-contact kernel. `response_tensor` reconstructs its response to every pair of probe directions as `uᵀ Π v`. `tensor_symmetric` proves symmetry, and `left_transverse` and `right_transverse` prove both Ward contractions vanish on every nonzero finite periodic grid at positive regulator. The overall physical normalization and transverse continuum coefficient remain open.
- `D4MomentumMeasure` derives the reciprocal basis from `LatticeSiteAction.basisR` and its proved inverse. `dual_pairing` gives the exact `2π` pairing with the physical site basis, `reciprocal_unique` proves uniqueness under that pairing, and `reciprocal_cell_volume` gives reciprocal volume `(2π/a)⁴/2`. For `N` periods along each primitive generator, `primitive_weight` gives Fourier sample weight `1/(2 a⁴ N⁴)`; `inverse_torus_volume` and `total_weight` verify the volume and mode-count normalization. `primitiveMomentum` supplies that grid's momentum map. Identifying it with the coordinate-period response grid requires matching their physical periods.
- `PrimitivePolarization` constructs the scalar-link response directly on `N` periods along each physical D₄ site generator. `root_coordinates` certifies integral coordinates for every hopping root in `E8Substrate.Channels.d4Basis`; `root_projection`, `symbol_wrap` and `leg_wrap` prove the reciprocal-grid phase and wrapping identities. The response tensor includes `D4MomentumMeasure.sampleWeight`. `weighted_response` reconstructs its physical Fourier-weighted response, and `tensor_symmetric`, `left_transverse`, `right_transverse` prove symmetry and both Ward contractions at positive regulator. This completes a normalized primitive-period finite model. Its transverse continuum and regulator limits remain open.
- `IntegratedSecondVariation` integrates `LatticeToContinuum.ym_second_difference` on any bounded region, deriving integrability from continuity. For a bounded measurable region with null boundary, continuously differentiable skew-Hermitian background and fluctuation fields with derivatives Lipschitz on compact sets, and parallel-transport links, `lattice_second_difference` gives convergence of the actual D₄ site-action second difference. `iterated_hessian` then takes the fluctuation-amplitude limit and obtains twice the integrated `q2` density. Spacing tends to zero first. This is the ungauge-fixed classical second variation; joint-limit and operator-domain control remain open.
- The classical gauge continuum theorems in `VaryingFields` and `LinkConsistency` fix the matrix size, representation-valued field and ordinary matrix trace before taking the spacing limit. Shared representation and trace across that limit are part of their parametrization. Selecting the physical group, representation and coupling remains an application premise.
- Admit the occupied typed sector and its supplied observation; derive its event schedule and price.
- `CyclicSeesaw.crossing_isometry_iff` characterizes a common crossing weight of unit norm by the isometry of its cyclic link.
- `CrossingScale` separates the crossing's map norm from its Hamiltonian rate. The actual gapped block `WallSeesaw.G Y` is Hermitian and has unitary coherent evolution for every link `Y`, including a cyclic link of weight 2 that fails `YᴴY = 1`. Evolution unitarity therefore supplies no unit-norm constraint on the Hamiltonian coupling. A common nonzero real rate can be absorbed into the isolated crossing's time parameter (`rate_time`, `normalize_rate`). A standalone isometric crossing contract, ratios to the other Hamiltonian terms, and a clock calibration require their own premises.
- `OtherWallStationary`: the wire has a nontrivial kernel exactly when the other wall's flip solves `δ³ = −κ_O0κ_O1κ_O2` (`nontrivial_kernel_iff`, `det_factor`); then `(1, −κ_O0/δ, κ_O0κ_O1/δ²)` is a stationary light state on the other wall (`null_vector`, `light_zero_mode`) occupying every label (`null_all_labels`), and `δ ≠ 0` (`flip_nonzero`). Economy selects it: with the flip and a light state as the option and any price zero exactly on stationary states (`energyPrice`), the most persistent options are exactly the stationary light states (`economy_selects`), so the flip is a root (`selected_flip`, `root_exists`): `|δ_O| = (K k²)^{1/3}`.
- `ColourRegister`: the wall's Dirac generators `β`, `αⱼ` have only scalar commutant on the four carrier axes (`commutant_scalar`), so an internal colour action that commutes with them cannot act on the axes (`colour_not_on_axes`). With colour a separate factor, flavor/wall operators `A ⊗ 1` commute with colour `1 ⊗ C` (`factor_commutes`) and flavor readouts do not see the colour state (`readout_colour_free`).
- `NativeExternal` connects the native wall to `AmplitudeTrace`. `VATrace.g` is the gamma set rebuilt from the wall Hamiltonian's own matrices (`g_eq`; `γ⁵ = Γ` by `WallChiralCurrent.gammaFive_eq`). One wall's block with kinetic vector `v` and detuning `δ` is the Dirac Hamiltonian at `p⃗ = v`, mass `δ` (`wall_block`; on the aligned-root line `v` is the root kinetic vector, ParticleSubstrate `RootFermion.root_wall_block`), and `u ∈ ker(p̸ − m)` exactly when `u` is its eigenmode of energy `p₀` (`kernel_iff_eigen`): the external spinors are native eigenmodes. The native current operators are the density and the velocities `αⱼ` (`J`, `J_eq`: `γ⁰γ^μ`), and between any two modes `u† J^μ P_L w = ū γ^μ P_L w` (`native_current`), the vertex bilinear. The `√(2p₀)` state normalization pairs with the invariant measure `d³p/(2p₀)`. Which protocol channels are the final states is ParticleAction work.
- `WallRestChirality` identifies the native density in the `(a, d, b, c)` wall
  basis and proves that chirality pairs rest eigenmodes at opposite energies
  (`opposite_energy`). Every normalized nonzero rest eigenmode has charged
  weight `1/2` (`charged_weight_half`). These are properties of the off-diagonal
  rest Hamiltonian `ExactZeroMode.H`. `NativeWallOffset.rest_offset_breaks_chirality`
  excludes anticommutation with the native grading around any common energy
  when the concrete rest Hamiltonian carries a nonzero one-wall lazy offset.
  E8Transfer `CertainTransferRate.common_tick_rate_ratio` gives the rate ratio on a
  common clock as the product of the conversion-factor ratio, the pulse-area
  ratio and the inverse duration ratio.
- `WallCurrentWeights` gives the exact current-weight split for the existing `WallChiralCurrent.projector` and `ChiralLightBand.PZ`. The charged light weight is on the second wall's negative-chirality components, and the charged gapped weight is on the first wall's negative-chirality components. `charged_gap_weight`, `charged_gap_le_total` and `all_gap_charged_iff` identify the retained gapped part, bound it by total gapped weight, and give the exact condition for equality. A protocol-row deficit also needs an external-state and final-channel readout.
- `ParticleAction.GappedGluedCrossing` checks the gapped link on the
  glued protocol register. Its equal-class factor swap and amplitude parity
  give the support of `WallExchange.back` and preserve the transported signed
  label. The directed link has zero direct light-to-light block. See the ParticleAction
  overview for the vacancy projection and the induced Schur mass.
- Cross-folder calibration checks: `E8Constants.FlavorDressing` and `ParticleTransfer.DressingEvent` concern reference-outlet dressing under their event/readout premises; identifying that loss with wall leakage is an additional construction. `AmplitudeTrace` already supplies the spin-sum/trace algebra and `WeakVertex` the supplied vertex's contact limit and kernel bases; connecting native external modes and their measured current to these objects remains upstream work.
- `NativeWallOffset.generator_split` embeds the existing lazy-event generator on one wall and retains the exact scalar offset `gap(p)/2` on that wall. On nonempty walls a nonzero offset is unequal to every global scalar shift (`global_shift_iff`). It commutes with an arbitrary Hermitian coupled block exactly when the offset coefficient or crossing link vanishes (`offset_commutes_iff`). With `p < 1/2` and `p ≠ 0`, adding the lazy generator differs from adding only its flip part by every possible global energy shift (`coupled_generators_differ`). These are generator statements; a wall-dependent time-dependent frame would also transform the crossing. The remaining physical event identification is tracked under other-wall detuning.
- `CompletionSelection.agreement_iff` characterizes full-operator agreement for an ambient update with the prescribed encoded action: it must fix the invisible complement pointwise.
- `CarrierGateCompletion.lookup_admission_iff` and `lookup_table` classify identity completion for all six supplied Weyl words. The admissible word indices are `{1,3,5}` in class 0, `{0,5}` in class 1 and `{2,5}` in class 2. The coordinate embedding distinguishes all carriers, so another permutation word cannot repair a failed case. A single involution pulse fixes the even modes at a phase return or when it preserves every antipodal pair. For a non-returning β pulse this holds exactly in class 1 (`beta_pulse`). These tests exclude single-pulse realizations; `PairedRootFlip` constructs a completed coherent beta circuit. Prices and native spatial/wall controls remain open.
- `EvenRootPhase` supplies a nonzero antipode-even carrier mode in every class and proves its coordinate readout vanishes (`mode_invisible`). The actual four-orthogonal-root circuit gives this mode the square of its visible-sector phase (`circuit_mode`); the library's `phaseI` gate therefore changes its sign (`phaseI_mode`). `no_independent_i_completion` rules out identity completion of `i · 1` by this four-root family even with independent pulse times and attempt parameters; the visible action forces all four root phases to `i` (`equal_phases_forced`). `no_i_completion` specializes this to a common clock. This is a full-label completion obstruction. Completion of the whole split update, compensation between gate factors and microscopic prices remain open.
- `CommonResponse.bookedCapacity` sums each booked visit's carried capacity
  times its registration weight using the unit-length local response law.
  The sum adds over disjoint visits and factors out a common capacity.
  The native route and the booked visits specify the inputs.
- `PairedRootFlip` gives a constructive identity completion of a coherent beta rotation for **all three carrier classes**, using scheduled phases of actual D4 root reflections. `compression_certificate` / `generator_compressed` certify the full-label paired generator; `block_exponential` cancels the primitive scalar terms exactly. The spinor class needs a four-root phase conjugation, with its inverse also an explicit root-phase program. `flip_completed` gives exactly the completed `LocalUnitary.rotation beta (gap(p)*t)`, `flip_unitary` proves full unitarity, and `flip_fixes_even` / `even_record_readout` preserve every even-sector state and observable at the end of the pulse. No auxiliary bank or supplied odd-only i-phase is used. `inverse_forward` replaces inverse parameters by the remaining forward phase period; its duration is nonnegative on the stated principal interval. This is a class-indexed family; `ClassBlindFlip` supplies the common class-blind alternative below. These results enlarge the mathematical circuit family and do not contradict the single-pulse or four-root common-i obstructions. Intermediate even-mode motion, full schedule prices, rate matching, integer clock calibration and selection of the complete event remain open. The parameter t controls the output angle; it is not the total circuit duration.
- `ClassBlindFlip` removes the need for a class-controlled schedule for beta. Its fixed signed four-root `block` has beta action in every odd sector; `SpinorEvenFrame` gives a complete even basis of the actual second-class carriers, without allocating a register. `echo_generator` certifies that the existing common odd i-phase reverses the unwanted even generator while retaining beta, and `echo_commutes` makes the refocusing exact at finite times. `pulse_completed`, `pulse_unitary` and `pulse_fixes_even` give the completed rotation using the same program in all three classes. The nonidentity even action of the i-phase is used and undone, consistent with `EvenRootPhase`'s obstruction. `forwardPulse_eq` replaces all inverse parameters by forward root phases. On `0 ≤ t ≤ 8*quarterTime p`, its sixteen serial pulse parameters are nonnegative (`forwardTimes_nonnegative`) and sum to `32*quarterTime p` (`forwardTimes_total`); this is the explicit chosen schedule, not an optimal duration or a hop-time calibration. Common rates, coherent phase admission, intermediate Margin, primitive prices, clock calibration and selection of the physical event law remain inputs.
- `ClassBlindFlip.certain_tick_duration_lower` and
  `certain_tick_duration_attained` settle the serial whole-tick timing of
  that exact sixteen-pulse program for a certain beta flip. The quarter-time
  must be a positive even number of ticks: the ledger includes both one
  quarter-time and half the requested flip parameter, while certainty needs
  an odd quarter-turn. The minimum is 64 ticks, attained with quarter-time
  2 and odd-sector action `iβ`. This rejects execution once per 43-tick frame
  for the checked circuit. `RootTransferPhase.half_pulse_word` gives the exact
  coherent product and duration for a supplied serial reflection word.
  On the same clock, a six-reflection crossing word brings the joint budget
  to at least 88 ticks (`certain_with_six_reflections_lower`).
  `full_turn_same_time_and_readout` gives two whole-tick executions on the
  minimum clock with the same completed native operator and serial duration
  but pulse areas `π/2` and `5π/2`. The matched endpoint and runtime alone
  leave the phase winding undetermined.
- `SplitClassBlindFlip.pulse_completed` proves that a shorter twelve-pulse
  word of the same primitive root phases produces exactly `iβ` on the odd
  sector and restores the even sector in all three carrier classes. Its
  duration is 24 root quarter-times. A one-tick quarter-time is realizable;
  a six-reflection serial crossing then brings the budget to 36 elapsed
  ticks (`one_tick_budget`). This fits the 43-phase period. A serial
  implementation that requires one active slot per elapsed pulse tick would
  exceed the 32 active slots. The native scheduler must specify which
  phases can carry the controls.
- `RootCliffordCompletion` extends the common beta echo to **chirality and all three internal alpha rotations**, with class-blind schedules of the same actual root phases. `half_phase` realizes primitive reflections at twice quarter-time; `pair_observed` supplies two-axis i-phases. `gamma_conjugates` and `alpha_conjugates` check the coordinate maps; `gamma_completed` / `alpha_completed` certify the full identity completions, `gammaPulse_unitary` / `alphaPulse_unitary` give unitarity, and `gamma_fixes_even` / `alpha_fixes_even` restore every even mode. `run_completed` and `run_fixes_even` extend this to any finite word of the five internal generators. The fixed chirality conjugator's beta echo lies inside the forward parameter interval (`gamma_time_interval`), and `pair_inverse_program` gives its inverse pair phases as forward primitive pulses. This uses and restores the full even action of the phase controls; its ingredients also give the completed common i phase below, while physical tensor-register allocation remains open. Selecting/pricing the actual native law, calibrating hop time, and implementing site-conditioned spatial transport and inter-wall crossing remain open.
- `CompletedCarrierPhase` constructs the **common odd i phase with identity on every even mode**. Three completed three-quarter rotations of the existing balanced diagonal involutions multiply to i (`diagonal_product`, `phase_completed`), with one involution obtained by primitive-root conjugation. This enlarged composite family leaves `EvenRootPhase`'s four-root obstruction intact. `phase_unitary` / `phase_fixes_even` check the full carrier action; `reflection_completed` removes the common i factor from the five quarter-turn internal instructions, giving their completed Hermitian generators. The program is class-blind and uses the existing coherent root-phase/common-rate contract; physical duration, primitive price and law selection remain inputs.
- `FiniteRootWordControls` extends smooth packet-link programming from one four-root pass to **any finite ordered root word**, including repeated passes and the empty program. `ordered_derivative` uses only active-generator/later-factor commutation; staggered slots make later factors idle, without requiring root generators to commute. `word_link` realizes the supplied word, `single_pass_word` / `single_pass_controls` recover the previous construction, and `listWord_append` retains concatenation order. `FiniteConfigurationControls.configuration_realized` localizes independently sized programs on separated edges; `d4_configuration_realized` supplies the existing D₄ geometry, giving one C² control field for all those finite programs. These are supplied packet/gauge-link data, distinct from the completed carrier-phase circuits above. Smooth spatial interpolation does not select a physical walk, derive event durations, or establish microscopic admission/prices.
- `CarrierAdmittance` keeps two distinct calculations: the abstract spacetime commutant (`commutant_chiral`, `scalar_on_reference`) and internal-coordinate displacement sums (`uniform_hop`, `single_hop_anisotropic`). The sums do not identify carrier axes with Dirac components or select physical carrier amplitudes.
- `ReferenceClassHop`: the reference's class is what separates them. With the wall Hamiltonian in each class and conserving exchanges `X a b` on the reference's wall, the reference (class `0`) stays a zero mode exactly when no exchange leaves its class (`stationary_iff`, from `act_reference`); such an exchange is then `X 0 0 · (1 + Γ)/2` and kills the reference wall's whole `−Γ` (light) sector (`out_of_reference_chiral`, `out_of_reference_kills_light`). Generation `g`'s carrier there involves class `0` exactly when `g ≠ 0` (`touches_reference_class`), so the direct insertion survives only for the label-`v` generation: `κ_R = (K, 0, 0)`, and the other two need a process that restores the reference. With `k` that process's amplitude and the other wall class-blind, the light factor at the resonance has `m₂/m₃ ≈ √(3/2) k/K` and `m₁ = 0` (numerical).
- `ExactZeroMode`: a null vector of the light mass `D₂ Y⁻¹ D₁ᴴ` gives a nonzero exact zero mode of the full two-wall Hamiltonian `[[0, V], [Vᴴ, G]]` (`exact_zero_mode`, with `x = (v, 0)` and the gapped part `−G⁻¹Vᴴx`). So at the economy resonance every protocol's lightest state is exactly massless on the wire, to all orders in the light–gapped coupling.
- Admit the occupied typed sector and its supplied observation; derive its event schedule and price.
- `ReferenceNode` proves class-incidence counts and equal-leg Schur-complement admittances (`restoring_two_classes`, `direct_three_classes`, `star_pair`, `star_three`). `NodeAmplitude.node_series` gives the conditional two-leg value α/2. The restoring process, host boundary and common event-duration/update map remain inputs; these identities do not select a Hamiltonian carrier ratio.
- `ReferenceNodeBoundary` distinguishes retained terminal ports from eliminated floating ports in the scalar conserving zero-energy network. `floating_center` and `floating_current` give the two-leg series response for any finite collection of free spectator leaves, and `floating_minimum` derives it by minimizing the full quadratic dissipation. No spectator leg must be deleted. `closed_host_current` cancels all symmetric internal host currents; `closed_host_response` keeps the same series response with an arbitrary finite host attached only to that node, under its steady local Kirchhoff balances and no other boundary. This does not apply to a driven host, transient storage or continuing open record flow. `loaded_current` retains both mutual coupling and host currents. `host_port_balance` / `spectator_load` reduce a passive spectator-to-host connection to its effective load; `host_series_iff` recovers the unloaded response exactly when that host connection vanishes. `closed_two_port_iff` makes the conservation boundary explicit: a closed inner two-port has zero host load, whereas conservation of the larger host-plus-protocol network alone does not imply this. Equal legs give `α/2` floating and the `α/3` mutual coefficient with an equal clamped spectator. Native occupancy, host boundary selection, finite-frequency dynamics and conversion to rates remain open.
- `PersistenceSelections` settles three admitted choices by pillars already used in the library. (1) Toll/Economy: holding a spectator port at a host potential is priced maintenance, so the unique cheapest boundary is zero load (`free_boundary_selected`), giving the equal-leg series admittance α/2 (`free_boundary_equal`); its identification with a Hamiltonian carrier ratio remains open. (2) Economy with the squared-energy price: the lazy `β` event's wall offset has positive price on every state with weight on its wall (`offset_price_pos`), the coherent paired-root and class-blind programs have none (`no_offset_price`), so the flip is the coherent event and the light masses are the wire's singular values. (3) Margin then Economy: a reference survives independent class phases exactly when every exchange column on its support vanishes (`robust_iff`); support on two or more classes touches every exchange (`two_classes_touch_all`), one class spares the opposite one (`one_class_spares_one`), under the stated Economy reading that each additional routed native exchange has positive cost, the cheapest robust reference occupies one class. The three formal support/robustness statements do not themselves define that candidate price or minimizer.
- Earlier class-record maintenance and finite class-pair schedule candidates were removed; details remain in git history. The reference-support selection is in `PersistenceSelections` (3). These retired candidates are not open tasks.
- `VectorEvenFrame` constructs all four normalized antipodal-pair sums of the eight actual vector-class carriers. `isometry`, `projector` and `range_iff_even` identify the complete even sector, while `odd_orthogonal` separates it from the carrier-coordinate contrasts. `axis_orbits` gives the singleton reference axis and the three other axes under coordinate permutations fixing it. `root_word` and `write_marker` certify explicit existing D4 simple-root words that move the reference-axis marker to each pair marker; their lengths are not minimum prices. `bank_even` retains the internal record-bank parity statement. No physical wall Hamiltonian is identified on these carrier coordinates. This supplies a carrier record space, not an independent protocol factor inside each generation.
- The earlier protocol-register calculations in `tools/register_candidates_check.py` are internal-coordinate diagnostics. They do not supply a physical Dirac placement or an admitted event price. The canonical spin/type/generation factors are in ParticleSubstrate `TypedModes`.
- **The reference's class (numerical, `tools/reference_class_check.py`).** With each native class exchange kept (the common scalar of `uniform_hop`) or suppressed, the stationary references are one class (the opposite exchange kept), an antisymmetric two-class combination (the two exchanges into the third class kept), or anything with no exchange. The numerical two-class test gives two heavy generations and makes the transfer through the reference's class the node one. The selection of one class is `PersistenceSelections` (3).
- `ConfinedAxialCurrent`: the weak vertex reads the axial current `J^μ Γ` (`vertex_split`), and its spatial part is the on-site spin, `αⱼ Γ = Σⱼ` (`alpha_gamma`, `axial_is_spin`), with `Γ` on both walls. The slice sign `diag(1, −1)` is not the charged chirality (`slice_not_chirality`), so its conserved link current is not the weak axial current. Numerically (`tools/slice_axial.py`) the confined spin-up carrier has weak axial charge `⟨Σ_z⟩ = 0.826, 0.759, 0.717, 0.692` on `n = 3…6` cubes (toward about `0.65`), while the slice current reads `0.22–0.45`. The pion source is the same operator through its divergence.

Paper II builds on the Paper I substrate (E8, clock Δ = 43) and supplies generic
finite dynamics, register/current/schedule constructions, gauge and scalar
transport limits, current algebra, and their audit boundaries. It imports nothing
from Papers III–VI; each later paper owns its own physical application.

Main result: `E8Action.Main.hermitian_action_response` — for a supplied finite
Hermitian `H`, unitary transport of a normalized `φ`, with two-branch response
`(1 − Re⟨φ,Uφ⟩)/2 = ‖φ − Uφ‖²/4` and a bounded fourth-order remainder from
`t²‖Hφ‖²`. `LinkEvolution` identifies the spectral transport with `exp(i t H)`.

## Module map (what you can use)

| Area | Canonical modules | Checked result and retained inputs | Not covered |
| --- | --- | --- | --- |
| Execution | `Execution/` (namespace `E8Action.Execution`) | The E8 records, wholes and vacuum cell, instances of `PersistenceMechanics.Execution`: see the section Execution below. | |
| Gauge price scale | `GaugePriceScale.basis_flags`, `survival_is_gibbs` | The flags of all colour basis carriers on a unitary loop sum to `Re tr(1 - U)/2`. With Tolls counted in registrations (`TollAmplitude`, `beta c_0 = 1`) and each loop read once per tick by the complete basis (`FlatPersistence.flat_iff`, Economy), survival is the D4 Gibbs weight at `beta = 1/2` on `Re tr(1 - U)`: `beta_W = N/2` (3/2 for colour), the strong-coupling side. | |
| Colour-singlet flux junction | `SingletJunction` | `sum_abs_ge` and `sum_abs_median` prove the one-axis bound and median equality. `junction_least` and `junction_attained` give the least total L1 length, `spread`. `spread_nonneg` and `spread_le_six` bound it by 0..6 links on the 3x3x3 cube. `spread_eq_zero_iff` says zero means all carriers occupy one site. Link price and interacting dynamics are separate. | |
| Minimal persistent cube | `MinimalCube` | `cube_interior_iff`: an `n³` cube has an interior vertex iff `n ≥ 3`, so `3×3×3` is the smallest volume-persistent cube; vertex counts `1`/`26`/`27` (moved from HadronSubstrate) | |
| Discrete causal structure | `DiscreteCausal` | The causal preorder on `ℕ × X` induced by the update stencil `Reach` (≤27 sites/tick): `causal_refl`, `causal_trans`, `causal_one_tick`; `CausallyTrapped`; `zero_clock_not_horizon` (a capacity point is not trapped) | Continuum metric / Lorentzian comparison |
| Spatial metric | `SpatialResponse` | Diagonal optical metric `g_ij = n_i² δ_ij = δ_ij/c_i²` from the same capacity ledger; `spatialMetric_from_index`, `spatialMetric_isotropic` (isotropy from an axis-independent load) | The optical-metric reading; off-diagonal shear |
| Coulomb kernel | `CoulombKernel`, `CubicGreenTail`, `TorusGreenTail`, `LatticeGreen3D`, `CubeGreen3` | canonical neutral-source `Kernel` (`lap G(·,y) x = δ_xy − 1/\|X\|`, symmetric, zero column mean) with `not_delta_kernel`/`isEmpty_delta_kernel` (old delta-source form empty), `neutral_source_sum_zero`, `neutral_lap_add_const` (normalization needed), `harmonic_const_of_connected`/`HarmonicKernelConstants`, uniqueness `Kernel.ext_green`/`Kernel.ext`, sample `singleton_kernel`, and `pairEnergy`/`pairEnergy_symm`; infinite-lattice heat-kernel Green function `CubicGreenTail.cubicGreen` (`heat1` product, `axisGreen`) with `axis_green_tail : n * axisGreen n → 1/(4π)`; periodic mean-zero torus Green function `TorusGreenTail.torusGreen` (periodized `heat1Cycle` product minus the `1/L³` zero mode), with `torusGreen_sub_cubicGreen_bound : \|torusGreen L x - cubicGreen x\| ≤ C/L` for `L ≥ 4`, `\|x_i\| ≤ L/4`, and `torus_green_axis_tail` / `torus_green_axis_error_ratio_bound` / `torus_green_axis_scaled_error_tendsto_zero` transferring `axis_green_tail` through `bulk_tail`; concrete Dirichlet 2/3/4-site path kernels `green2/green3/green4` with `pathLap*_green*` (`lap G = δ`); exact rational Dirichlet Green functions on the `2×2×2` interior (`greenCube`, `cubeLap_green`) and on the `3×3×3` cube (`greenCube3`, `cube3Lap_green`, `greenCube3_symm`), namespace `E8Action.LatticeGreen` (moved from PMAtoms) | `solvable_iff` and `kernel_exists` for connected substrates. The charge source, boundary choice, and the cubic substrate geometry and unit spacing remain application hypotheses |
| Lattice Maxwell equations | `MaxwellLattice` | The action is the substrate **D₄ triangle action** (`GaugeContinuum.maxwell_limit`, `D4Gauge.tri`), not a separate generic Wilson action: `d4_triangle_density_limit` converges to `canonicalMaxwellDensity` / `substrateActionDensity`, with exact finite-difference variation `substrate_variation_identity` and source form `substrate_sourced_variation_identity` (boundary derivative `hasDerivAt_substrate_boundary`). Exact link-phase source-free identities (`bianchi`, `faraday`, `no_magnetic_charge`), source conservation and neutrality (`source_conserved_of_divF`/`_divSin`, `sum_source_zero_of_divF`, `ResponseLaw.response_source_neutral`). `one_time_signs` derives one time axis from `E8Substrate.Derived.one_time`; the positive D₄ action gives the **Euclidean** Ampère law `curl B + ∂₀E = J` (`ampereSource`, `euclidean_continuum_gauss_ampere_components`). Smooth continuum field equals `VaryingFields.fieldStrength`; continuum Bianchi/no-magnetic-charge; `divSin_smooth_limit_c3` proves the coordinate-chart scaled sine divergence limit for `C³` fields and `continuum_sourced_maxwell_smooth` gives the Euclidean sourced equation. The real-time sign `LorentzianWickSign` is derived in `TimeSign`; with it `real_time_ampere_of_lorentzian_sign` gives `curl B − ∂₀E = J`, and real-time source-free plane waves have `ω² = \|k\|²` and obey the d'Alembert wave equation (`lorentzian_plane_wave_light_speed`, `lorentzian_plane_wave_wave_equation`); Euclidean source-free waves do not propagate (`euclidean_plane_wave_no_propagation`) | Cubic geometry and unit spacing remain hypotheses; connect the equations to timed receiver operations and electric normalization |
| Discrete response law | `ResponseLaw` | Laplacian on the actual axis-neighbour adjacency: `lap_const` (uniform load → no field), `lap_sum_zero` (antisymmetric double sum), `response_source_neutral` (a static source must sum to zero) | The source distribution; continuum limit |
| Gravitational weak field | `WeakField` | Capacity ledger `C=ν−K`, index `ν/C`, clock `C/ν`; the identification `g_00=−(1+2Φ)` for the paper's linearized pair and the exact clock-squared pair; `Φ=−K/ν+K²/(2ν²)`, strictly attractive | The response law selecting the readout; spatial metric, field equation, global causal structure |
| Gravity of one round load | `CapacityMetric` | With radial light at `(ν−K)/ν` and equal shares in time and radius, the Einstein tensor is the deficit's flux and Laplacian (`einstein_of_load`). Conserved flux gives `K/ν = ρ/r` (`conserved_flux_profile`), which is Schwarzschild exactly (`schwarzschild`). The horizon is full capacity (`light_stops_iff`). A closed lattice adds a positive uniform background (`closed_background`, `point_load`) | Equal shares come from `CountedEvents`. Loads that are not round, moving loads; the size of `ρ` |
| Sign of time | `TimeSign` | `ampere_wave_iff`: a source-free wave obeys `s A'' = k² A`. `bounded_iff`: every wave stays bounded exactly when `s < 0`. `all_persist_iff`: with time weighted like space, every wave persists (`Distinguishability.Persists`) exactly when `s = −1`. `real_time_ampere`: so `curl B − ∂₀E = J` | The field equation is read as the rule that moves time forward |
| The triangle action as a rule in time | `TriangleTime` | `two_clock_links`: a sign for time has one weight `w` to choose. `clock_split`: the triangles with clock links read `96 E² + 48 B²`, the others `48 B²`. `equal_weight_stops`: with equal weight light has speed zero. `unit_speed_iff`: speed one needs `w = 1/3`. `runs_away`, `no_weight`: for each `w` below one a field runs away, and from one on no long wave travels. | |
| A link with a rate | `LinkRate` | Conditional: the rate and its price `g` are supplied. For every `g`: `step_injective`, `step_frame`, `charge_kept`, `closed_surface`, `pair_surface`, `energy_kept`. On the slice: `cost_wave`, `light` (`1 − cos ω = 2g(1 − cos h)`, two transverse waves), `top_runs` (`g ≥ 1/2` runs away), `slow` (below that, less than half a hop for each update). | |
| **The link system** | `Link/`, start at `LinkPillars` (names stay `E8Action.X`) | All six pillars in one table. `few_at_all_times`: large numbers on a link are rare at all times, from the kept bill, with no top and no budget put in. `ends_read`, `one_apart`, `hop_writes`, `least_toll` | No register holds the number, and the form of its price is a premise |
| The six pillars of a link with a rate (older step) | `LinkRecord` | A link read as a channel of information theory. `LinkRate` has Protocol, a supplied Toll, and Governor below `g = 1/2`; it lacks Capacity, Map and Margin. `whole_price`: whole messages need a whole price. `no_whole_rule`: then the links do not act on one another, or a field runs away. | |
| Charges and links in one pulse | `LinkWorld` | `must_write`: a hop that does not write its link breaks the law of Gauss. `move_keeps`, `pulse_law`: with hops that write, rounds and prices the whole pulse keeps the law at each place, to all orders. | The sizes of the terms. `E8Transitions.OneNumber` leaves one. |
| Linear ripples | `LinearGravity` | `lattice_cost_eq`: every quadratic cost with the lattice's symmetry is a combination of nine. `lattice_cost_unique`: ignoring relabelling leaves only the Einstein cost. `relabelling_invariant_iff`: the ratio `(1, −2, 2, −1)` for any metric signs. `quadraticVariation_eq`: varying it gives the linearized Einstein tensor. `off_null_relabelling`, `null_waves`: up to relabelling, source-free ripples travel at light speed and there are exactly two. `standing_ripple_iff`, `sign_of_ripples`: the sign of time comes from persistence, as for light | Relabelling costs nothing (premise). True for any four-direction lattice with this symmetry; the D₄ stencil is not checked |
| Events counted, not named | `CountedEvents` | `keeps_every_sum_iff`: the free relabellings are the bijections. `counted_cost_unique`: shifts that keep the count already leave only the Einstein cost. `traceFree_iff`: for waves its trace-free equation is the full one. `count_iff_equal_shares`, `metric_of_count`: an unchanged count is equal shares, and with the light speed it fixes the metric. `round_load`: outside a round load `K/ν = ρ/r + Λ r²/3`, with `ρ` and `Λ` constants of integration | Volume counts events; smooth volume-keeping shifts stand for permutations; the trace-free equation in a strong field |
| Free fall | `FreeFall` | `one_shift_removes`: exactly one relabelling removes the first differences of the metric at a site. `removal_keeps_count`: it keeps a uniform count, so it costs nothing. `fall_ricci`, `traceFree_strong`: the ripple equation in falling names is the full trace-free Einstein equation, for any curvature | The rule at a site is linear in second differences |
| Carrier direction | `LightShare` | `packet_cancels` gives zero mean for any odd projection of the 16 internal vectors. `shared_shift` permits a common external translation. `class_constants` leaves two fixed directions for class-preserving root phases. `block_speed` requires identical mean steps on all separately conserved blocks of a smooth equal branch. | The geometric channel measure gives no mixing word. |
| Transport and light | `LightShare` | `port_arrival` routes live and record doublets oppositely, swapping at the reference. `idle_coordinate`, `moving_support` exclude a nontrivial uniform phase there. `transverse_wave` gives both Maxwell directions along axis three. | Derive the loaded transverse field update. The reference protocol alone supplies no photon identification. |
| History and transfer | `Survival`, `SelectedSampling`, `Reconstruction`, `PersistenceSelection` | Conditional history selection and transfer reconstruction; `exp(−β cost)`, `β>0` makes greatest survival equivalent to minimum cost. Cost functional and admissible choices remain inputs. | |
| Toll to amplitude | `TollAmplitude` | A label with Toll `T` (expected registrations) keeps wire amplitude `exp(−T/2)`. Form from Paper I (`NetCost`, `HazardForm`, `EffectiveAction`); scale `β c₀ = 1` from the rare-registration limit `(1 − T/N)^N → exp(−T)` for the unflagged branch (`rare_registration_limit`, `scale_of_limit`, `unflagged_scale`). Floors cancel (`amplitude_ratio`); a ratio `r` is a Toll difference `2 log r` (`ratio_ge_iff`); not affine (`no_affine_form`); a single retained port keeps `1 − f < exp(−f)` (`retained_below_survival`). | Premise: the wire amplitude is the unflagged branch's. The schedule is not selected. |
| Diagonal readouts | `DiagonalReadout` | For Hermitian `H = diag(q)`: transport `diag(exp(i t q_c))` (`transport_eq_diagonal`), flag `flag(t q_c) = sin²(t q_c/2)` (`transport_flag`, `flag_eq_sin_sq`); flag at `n x` is the Chebyshev polynomial `(1 − T_n(1 − 2f))/2` (`flag_mul`; `flag_two`, `flag_three`); schedule Toll `floor + Σ wᵢ flag(tᵢ q)` with floor-free differences and amplitude ratios `exp(−ΔT/2)` (`diagonalPhaseFlagCost_sub`, `amplitude_ratio`). Used by `ParticleAction.VacancyProjection.hypercharge_eq_diagonal`, `hypercharge_flag` (and through them `ProtocolFlagCosts`, `ChargedInsertion`, `VacancyPreparation`). | — |
| Loop series | `LoopSeries.neumann`, `amplitude_series`, `tail_bound` | the loop expansion's general form on the finite substrate with remainder | |
| Spinor vertex | `SpinorVertex`, `Compton`, `LoopWard`, `InclusiveRate`; ParticleSubstrate `RootVertex` | For any block function the contracted vertex is the block's finite difference and the propagator Ward–Takahashi identity holds at finite `q` (`propagator_ward`), so `Z₁ = Z₂` holds on the substrate; the sum of the two tree Compton diagrams vanishes when the outgoing photon is contracted with its momentum, for on-shell external states and invertible intermediate propagators (`Compton.compton_ward`); summed over any loop set the contracted vertex is the self-energy difference (`LoopWard.loop_ward`). On the aligned-root line the vertex is `−Σⱼ qⱼ αⱼ` plus a remainder bounded per root (`RootVertex.fixed_ward_gap`, `coeff_gap`): `O(a²)` relative from the kinetic part, `O(a)` from the Wilson scalar. On a finite substrate the inclusive rate is the absorptive part of one forward amplitude, exactly (`InclusiveRate.optical`): no infrared regulator. | Cutoff-region size of finite parts: the library-wide lattice-to-continuum limit. |
| Action response | `Operators`, `CommonResponse`, `HermitianTransport`, `LinkExpansion`, `LinkEvolution`, `MainTheorem` | Hermitian evolution, comparison response and controlled quadratic expansion for the supplied generator/readout. | |
| Comparison implementation | `ComparisonFactorization`, `BranchGateBoundary`, `BranchMixerSynthesis`, `BranchPulseContract`, `ControllerHamiltonian` | Exact Hadamard-test factorization and conditional pulse construction; permutations and diagonal phases alone cannot synthesize the branch mixer. Admission, locality and prices are separate. | |
| Restoration and pricing | `FiniteRestorationBridge`, `DifferentialRestoration`, `FiniteLinearizationBoundary`, `CoherentComparisonRepair`, `RestorationResponse`, `EventAccounting`, `CarrierEvents`, `CarrierCost`, `RefreshSchedule` | Finite/differentiable bridges, conservative reset and minimum execution for specified jobs. Net response is not automatically accumulated primitive expenditure. | |
| Carrier readout | `SubstrateReflection`, `CarrierReferenceCycle`, `CarrierProbe`, `ClockControlledRoot`, `MatchedLatticeProbe`, `ScheduledReadout`, `ReadoutGateBoundary`, `ParityReadoutCircuit`, `InBandRootReadout` | Actual-root events and conditional probes/readouts; an autonomous clock trace alone does not measure a nonconstant carrier bit. | |
| Root reconstruction | `RootTransfer`, `RootTransferPhase`, `RootTransferAccounting`, `RootBranchEncoding`, `RootPulseEvents`, `ActualRootRepair` | Lazy statistical root transfer, logarithmic generator, quarter-phase preparation and carrier repair; label-change and comparison events have distinct probabilities. | |
| Finite reference protocol | `RecordTransport`, `WalkRecordTransport`, `WalkReferenceCoupling`, `WalkReferenceProtocol`, `WalkReferenceCycle`, `RootWalkEncoding`, `RootCarrierWalk`, `RootCarrierCycle` | Exact FIFO retention, sharp finite-memory horizon, coupling and full reference walk. No irreversible erasure or free fresh records inferred. | |
| Native states and sources | `RootReferencePreparation`, `ReferenceSourceBoundary`, `NativeCarrierProtocol`, `NativeCarrierState`, `SiteSeparation`, `NativeReferenceBackground`, `FullCarrierIdentification` | Known-seed conversion; reversible native configurations and one-hot amplitude lift; occupied cells are kept and occupied sites are not; stationary reference classification and conditional minimization; obstructions to full-space root/Clifford identifications. | |
| Continuing record supply | `RecordSupply`, `HomogeneousRouting`, `OpenReferenceFlow`, `PrimitiveRecordBoundary` | Disturbances exported into records; for the specified routing/clean-record contract, exact maintenance forever iff the backward orbit is open; finite substrates return. Homogeneous routings are translations **under an explicit homogeneity hypothesis**. | |
| Typed placement | Separate spacetime spin/wall and internal carrier type; generic banks and observations remain supplied. | ParticleSubstrate `TypedModes.onSites`, `liftInternal`; E8Action `SectorObservation`, `RegisterHamiltonian`. | |
| Full-label observation and locality | `StateIdentification`, `LocalIsometricDynamics`, `ExponentialLocality`, `NativeLocalityBoundary` | Exact observation and two full-label completions. The directional-exponential choice has tails; the on-site isometric/identity-complement choice is unitary with the original finite stencil, all-state readout and no added labels. Primitive admission/prices remain open. | |
| Fermion spectrum and split | `Dirac`, `DomainWall`, `DetuningGap`, `DomainWallSpectrum`, `ConfinedCarrier`, `ConfinedWalk`, `ConcreteFermion`, `ConcreteSpectrum`, `SignedSpectrum`, `EnergyCounts`, `WallDispersion`, `DiracEnergy`, `WallSeesaw`, `WallExchange` | Supplied two-wall Hamiltonian, signed branches, positive-state existence, link-dependent seesaw. Representation, link and occupied branches are not selected by these spectrum modules; statistics is a separate premise (`CarrierStatistics`: exchange sign under the exchange-as-relative-turn reading). | |
| Controlled propagation | `LocalUnitary`, `SplitUpdate`, `WallCoin`, `SpatialContinuum`, `ReferenceWalkParity` | Local unitary factors, the on-site wall algebra and branch dispersion. The tick is the aligned-root word (ParticleSubstrate `RootTick.root_tick_exp`). Physical clock calibration and full field/interacting limits remain open. | |
| Chiral anomaly on the substrate | `FermionFlip`, E8Transfer `WallTransfer`, `InertiaStability` | Fermion statistics make the many-flavor flip amplitude `det M` (`flip_amplitude`); chirality changes only by transfer between the walls and a flavor-blind background transfers equally (`chirality_change`, `flavor_blind_transfer`), so a winding-`n` history carries `(det M)ⁿ`; the negative-mode count of an invertible Hermitian family is locally constant (`negCount_locallyConstant`, Sylvester's inertia), giving an integer charge without Lüscher. | |
| Gauge and scalar transport | `D4Gauge`, `GaugeContinuum`, `VaryingFields`, `LinkConsistency`, `GaugeTransport`, `ReferenceSampling`, `SummedReference`, `ReadoutAdditivity`, `ScalarTransport`, `CompactTransport` | Pointwise D₄ density limits, cubic-consistent link robustness, link extraction from a supplied linear hop, reference readout and scalar kinetic normalization. `CompactTransport.compact_transport_premises`: transports of a compactly supported C² connection are cubically consistent with it and it is `C^{1,1}`, so those two premises reduce to "the links are transports". | |
| Gauge fluctuations and running | `RunningCoefficients`, `RunningResponse`, `ContactRunning`, `ContactFierz`, `LoopMeasure`, `LeadingLog`, `FiniteKernel` (the finite 1/k^6 kernel on the substrate, gap 4 pi^2 a^2 ln(M/mu)), `MassiveKernel` (the massive master integral `1/(k^2+Delta)^3` = pi^2/(2 Delta) on the substrate over the whole zone, gap O(a^2 ln(1/(a^2 Delta))); Feynman combination is algebraic, `feynman_two`), `ShiftedKernel` (the vertex's three substrate propagators combined; the continuum's shift `l = k + u p + v q` holds on the substrate up to `(16a^2\|l\|^4 + 64a^2(\|p\|^2+\|q\|^2)^2)/(\|l\|^2+Delta)^4` pointwise, `shifted_gap`; `feynman_three` combines the three substrate propagators), `ShiftedZone` (the combined vertex kernel over the whole D4 zone is pi^2/(2 Delta) up to O(a^2 ln(1/(a^2 Delta))) for 20a(\|p\|+\|q\|) <= 1, `zone_shifted`; the symbol moves by at most 3\|d\|/a + \|d\|^2 under a shift, `symbol_shift_lower`), `SubstrateLimit` (√symbol is 1-Lipschitz, `sqrt_symbol_shift`; uniform domination of every leg, `combined_lower_uniform`; the zone vertex integral with any constant or linear numerator tends to the continuum's, `vertex_tendsto`; the vertex minus the self-energy with the quadratic UV numerator too, `vertex_diff_tendsto`), `VertexParam` (the same limit with masses and external momenta that move with the spacing, under a mass floor and a momentum bound, `vertex_tendsto_param`; shared step for the electron loop's poles and the two-loop inner momentum), `D4Dispersion` (every line's energy is the pole of the D4 symbol in the time direction: the symbol is a polynomial in the four cosines, `symbol_eq_rootPoly`, continued as cos -> cosh, `contSymbol_real`; closed-form pole `poleCosh`, `pole_zero`; 2(C-1)/a^2 = \|k\|^2 + m^2 up to a^2(3/8\|k\|^4 + 1/4\|k\|^2 m^2), `pole_uniform`; `cosh_energy`, `energy_sq_uniform`; the massless line has E^2 >= \|k\|^2/4, `photon_floor`), `RealEmission` (the torus momenta are exact labels and the substrate changes only the energies, `energy_uniform`; above a photon cut the substrate's real-emission sum tends to the continuum integral with the spacing tied to the torus, `substrate_rate_tendsto` via `StateCounting.phaseSpace_uniform`), `SoftRegion` (below the cut the combined real plus virtual share is at most 13C((M+1)/n)^2 at every torus, `soft_share_le`, from the lattice sum `inv_sum_le`; the substrate photon is never slower than half, `photon_speed`; `eikonal_recoil`; spacing and volume together, `joint_limit`), `SpectralForm` (the dressed propagator on a finite substrate is a sum of poles with positive residues, `resolvent_spectral`; a rate linear in it is the weighted sum of one-pole rates, `dispersive_rate`), `Decoupling` (the massive shell in closed form, `massive_shell`; above its mass a lepton runs with the log up to 2π²m²/μ₁², `light_runs`; below it the shell is at most π²μ₂⁴/(2m⁴), `heavy_frozen`; on the substrate with the D4 kernel 1/(symbol+m²)², `massive_gap`, `lattice_shell`, `lattice_light_runs`, `lattice_heavy_frozen`, each with an extra (2/3)a²π²(M²−μ²)), `PolarizationAverage`, `ShellMoments`, `PolarizationRemainder`, `Polarization*` (subtracted lattice chain, ending in `PolarizationShellIntegral`), `FlatPersistence`, `GaugeFluctuation`, `FluctuationIdentities`, `FluctuationClosure`, `ContinuumFields`, `LandauDegeneracy`, `LatticeToContinuum` | Spin/orbital kernel coefficients, gauge-fixed Hessian and Ward algebra, finite-dimensional ghost determinant power, concrete field identities, strip-centre density and pointwise lattice-to-continuum second variation. `IntegratedSecondVariation` adds the integrated classical iterated limit. Quantum measure, joint-limit and operator-domain control remain open. | |
| D₄ Brillouin-zone lower bound | `ZoneBound` (`root_cos_sum`, `root_sum_s_form`, `zone_lower`, `symbol_zone_lower`); `FiniteKernel.zone_finite` | On the 24-cell zone `\|x_i\| ≤ π`, `Σ\|x_i\| ≤ 2π`, the root sum is `2(12 + Σcos² − (Σcos)²) = 4(3Σs − Σ_{i<j}s_i s_j)` and is at least `κ\|x\|²` with `κ = 6/π²`; hence `symbol a w ≥ (κ/6)\|w\|²`. Any positive constant serves the `O(a²)` remainder; the sharp one is `16/π²` at `(π,π,0,0)`. `FiniteKernel.zone_finite` combines this bound with `shell_finite` and `continuum_tail` to control the finite kernel over the whole zone outside `‖k‖ > μ`. | |
| Currents and decay foundations | `ChargedCurrent`, `NeutralCurrent`, `ContactMatching`, `WallChiralCurrent`, `ChiralityConvention`, `ChiralLightBand`, `VATrace`, `MassiveVATrace`, `SpinorCompleteness`, `AmplitudeTrace`, `WeakVertex` | Charged/neutral normalization, su(2) doublet algebra (`T3`, `commutator_*`, `anticommutator_Tp_Tm`), V−A projector `P_L` (idempotent/Hermitian/rank two), wall-projector algebra, spin sums, bilinear-to-trace amplitude and factor 64, contact matching and kernel-basis existence. `ChiralityConvention.projector_eq_fromBlocks_PL` identifies the wall projector with block-diagonal `P_L`; `projector_unique_on_kernel` forces it on the zero kernel from the reference conditions; `ChiralLightBand` extends it to the light band through first order in `k` (the projected Hamiltonian commutes with the wall chirality). Physical interaction, mediator, external states and phase-space remain application inputs. | |

## Execution (`Execution/`, namespace `E8Action.Execution`)

An object's own substrate execution read as a six-pillar `PersistenceMechanics.PillarNecessity.Model`,
in three layers: **records** (one object), **interfaces** (a composite and its parts, Paper III's
three nested rules), **transitions** (one execution handing off to others). The three general
shapes are substrate-free and live in `PersistenceMechanics.Execution` (`AdmittedExecution`,
`CompositeExecution`, `TransitionExecution`; PersistenceMechanics OVERVIEW, "Execution"). This
directory holds the E8 instances. Open work: TODO.

| Module | Layer | Checked results |
| --- | --- | --- |
| `ModeRecord` | record | A record on an eigenmode `v` of `H`: clock and amplitude under `exp(-i tau H)`, eigenphase per tick `E tau` (`modeUpdate_mode`), feedback the conserved norm (`nsq_phase`); `modeRecord_six_pillars`; booked capacity over `T` ticks `toll * T * sin^2(E tau/2)` (`recordBooking_eq`). |
| `RestExecution` | record | The record-at-rest model: intake `pi` per tick, demand `theta`, viable half-link cell (`nearest_site`), Protocol a coherent `UnitaryProtocol` (`restExecution_persists`). |
| `RestProtocol` | record | On `ReferenceDetuning.Hw d 0` the first wall's `beta = +1` state and reference site 0 form a scalar pair, uncoupled with drives `d`, `0` without the hop (`noHop_pair`, `noHop_unlocks`), coherent iff the hop is present; eigenmode `restMode`, energy `sqrt(d^2+1)` (the gapped branch); `restRecord`. Also the rest Hamiltonian's wall facts (`hop_has_kernel`, `single_wall_reference_counterexample`, `nonzero_energy_both_walls`) and the split-update Governor (`split_update_governor`). |
| `WallDrives`, `MovingRecord` | record | In motion the walls are driven `+-epsilon` (`opposite_drives`), joined by the light mass `m`; `movingProtocol` coherent iff `m != 0`; `lightRecord` (eigenmode of `[[epsilon, m], [m, -epsilon]]`), `lightRecord_six_pillars`; `null_mode_decoheres` (zero light mass cannot persist in motion). |
| `PersistingSelection` | record | Over persisting (non-stationary) options the energy price has no minimum (`no_persisting_minimum`); with a floor the floor options are selected (`floor_selects`): the lightest moving mass is a floor (`PersistenceMechanics.FloorSelection`). |
| `HandoffUpdate` | composite whole | One joint update per tick keeps `a` on the parent and hands `b` to a fresh channel slot, `\|a\|^2 + \|b\|^2 = 1`. The weight is conserved (`weight_conserved`); the parent's weight is `\|a\|^(2n)`, and with `\|a\|^2 = exp(-c)` it is the decay law's survival `exp(-c n)` (`whole_survival`); every `c >= 0` has such a split (`ofCost`); a width `Gamma` gives `c = Gamma/Delta` (`ofWidth_survival`); with no open channel the whole keeps its weight (`closed_persists`: the proton). The whole's record is the parent component; `c` is the channel's (Decay `MuonDecay.tickCost`). |
| `VacuumCell` | stationary record | The vacuum cell (`PersistenceMechanics.StationaryNecessity`): lines of intake `pi` per tick, demand per tick, Toll the physical tick (`ClockScale.recordTick`). `persists_iff` (persists iff demand fits the lines), `reference_persists` (zero-mode background), `service_persists`. Line count: the payload needs one line per channel, sixteen (a line keeps its internal label, ParticleSubstrate `RecordLabels.species_conserved`; Constants `BalancedAvailability.vacuum_cell_serves`); the gauge service two, the least that persists (Constants `VacuumCellService.gauge_lines_least`). |
| `NodeBill` | price of a node | A vacuum node, a rest record on it and the minimal defect of the six-term sum are three objects. The background takes `0` above itself, and the total does not show (`zero_is_relative`). For one refresh the rest record `sqrt(d^2+1)` (`rest_bill`) and the defect `Z`. So `Z` is no threshold (`below_index`, `vacuum_below_index`). As a demand of phase `Z` would need two lines (`index_needs_two`). The reserve reads the count of ticks (`reserve_is_clock`), and the amplitude stores none (`amplitude_keeps_none`). |
| `JointRest` | two records | Two carriers at rest with entangled spins are two whole records on one orbit (that they are at two sites is a premise) (`view_lasts`, `singlet_two_nodes`), and no end has a state of its own (`end_mixed`). The bill is that of two nodes (`joint_bill`). One carrier on many sites has the bill of one (`spread_bill`). An update that keeps the generator does not turn one into two (`no_free_division`). |

**Pillars of the record at rest and in motion** (`restRecord`, `lightRecord`):

| Pillar | Reading | Status |
| --- | --- | --- |
| Toll | one tick per update, `tollFloor = 1` | forced (discrete update) |
| Governor | feedback is the amplitude norm, conserved by the unitary update | derived (`nsq_phase`, `split_update_governor`) |
| Protocol | two walls as a `UnitaryProtocol`; coupling the hop at rest (gapped branch), the light mass in motion | derived (`restProtocol_coherent`, `movingProtocol_coherent`; necessity `unitary_protocol_necessary`) |
| Capacity | demand the eigenphase per tick (derived from the update); intake the line budget `pi` per tick | demand derived; the budget `pi` is the readout's principal range (`principal_range`; ParticleSubstrate `SectorPillarsCPG.lineIntake`, `AlignedRestPhase.line_phase_bound`); one mode record is one line, which holds at most `pi Delta` electron masses at the forced tick (`single_line_iff`, `tick_forced`); heavier objects span more lines (`LineCount`) |
| Map | reference phase held; drift `theta` per tick from the update; tolerance `pi` (principal branch, the same `pi` as Capacity's intake) | drift derived; the gain bound `theta <= mapGain * pi` derived (`map_gain_covers`, `PillarNecessity.drift_le_gain_bound`); tolerance `pi` derived from the readout (`ModeRecord.principal_range`: the flag `sin^2(x/2)` tells phases apart exactly on `[0, pi]`); `mapGain = 1` is one admissible gain |
| Margin | displacement from the site; viable the interior of the positions read as the record's site | derived: every site readout that respects lattice translation and reflection (Closure) and reads a site from one cell has the viable cell `(-1/2, 1/2)` (`SiteReadout.site_cell`); `round` is one (`viable_is_site_cell`) |

**Necessity and price.** `Execution/` proves which pillars a record must have; E8Substrate's
six-term index prices a minimal defect's pillars per cycle (`Z_geo = 1/alpha`; E8Substrate
OVERVIEW, "Six terms"). `Execution/DefectPrice` holds the bridge theorems. Term by term:

| Pillar | Price per cycle (E8Substrate) | Record (here) | Relation |
| --- | --- | --- | --- |
| Capacity | `pi Delta`: the largest causal boundary, one transition per boundary edge (`CapacityBarbier.capacity_is_max`) | intake `pi` per tick, `pi Delta` per refresh (ParticleSubstrate `LineCount.line_maximum_in_events`, `ModeRecord.single_line_iff`) | **the same number two ways** (`DefectPrice.capacity_two_ways`); a minimal defect saturates one line |
| Map | `chi` closures of the boundary per cycle (`Descartes.descartes`) | reference held, drift corrected (`map_gain_covers`) | the defect's closures; the lepton rows carry `-chi`, an owned boundary's shared references (ParticleConstants) |
| Margin | one configuration among description, local tree and cone (`PersistenceCounts.causal_cone_card`) | robust distance to the site cell (`viable_is_site_cell`) | the cone `Delta^2` is shared with the nucleon base (HadronConstants `NucleonBase`) and the ParticleConstants margin at provision `Delta` |
| Governor | `chi/Delta` per slot, removed (`ImpedanceTerms.governor_uniform`) | feedback bounded (conserved norm) | the defect's turning credit per slot; HadronSubstrate `ImpedanceTerms.governor_baseline` |
| Toll | the probability a transition preserves the defect (`PersistenceEvents.toll_persistence`) | a positive tick floor (`ClockScale.recordTick`) | two factors of one price `c₀ f`: System 2's term is `f`; the record's floor is a per-transition duration, read as `c₀` (a reading; `DefectPrice`); `f` from the record: ParticleSubstrate `VertexTicks.toll_from_update` (the keeping filter is the record's valid returns under its refresh) and `record_protocol` (`1/167`) |
| Protocol | the coordinated successor among `R_M - sigma` addresses, removed (`PersistenceEvents.protocol_persistence`) | coherent exchange between the walls (`UnitaryProtocol`) | same split: the record's Protocol must be present (its update is a function, one successor); System 2 prices how often that successor is the coordinated one (`1/167`, removed) |

## Shared state/controller and register layer

The native machine files are in [E8Action/Machine](../E8Action/Machine.lean).
They share the E8Action build layer. The downstream
[transport library](../ParticleSubstrate/OVERVIEW.md) owns the node handoff and its
record lifecycle.

### Who owns what: two carriers, links and conditions

Five questions are kept apart. **Written down:** is there such a map? **On the registers:** does it act on full and empty slots with an exact readout? **Allowed:** does `Admission` let it in? **Priced:** is its cost given? **Chosen:** does PM or E8 say that the tick runs it? `Admission` lets in each unitary that is local, so "allowed" says little.

| Concept | Owner | On the registers | Priced | Chosen |
| --- | --- | --- | --- | --- |
| Slots, full or empty, and their tick | `NativeCarrierState`, `NativeCarrierProtocol` | Yes | Counted by events (`CarrierCost`) | The routing is supplied |
| Two banks with a label each | `IndependentRegisters` | Yes | No | Supplied |
| Any table on one bank | `RegisterHamiltonian` | Yes | No | Supplied |
| Sums and products of relabelings | `RegisterPrograms` | Yes | No | Supplied |
| A product act on two banks | `RegisterInteraction` | Yes | No | Supplied |
| Any permutation of pairs, and its phases | `RegisterControl` | Yes | No | Supplied |
| One root pulse on one carrier | `CarrierRootGate`, `RootTransferPhase` | Yes | `RootPulseEvents`, `RootTransferAccounting` | The rate is not |
| **One root pulse on a pair** | `RegisterExchange.root_pulse`, on `RegisterInteraction` | Yes | No | **No** |
| **An exchange that keeps a sum** | `RegisterExchange.exchange`, on `RegisterControl` and `PersistenceMechanics.KeptMove` | Yes | No | **No**. No program gives it (`carrier_exchange`) |
| A root that is switched | `ClockControlledRoot` (by the clock), `InBandRootReadout` (parity of one address) | On lattice addresses | The read is | The schedule is supplied |
| Coherent links of a packet | `NativeCoherentLinks`, `NativePacketLinks`, `NativePacketUpdate`, `ConfigurationControls` | Yes, on carrier labels | By the action | The controls are supplied. **They turn what crosses, and hold no number** |
| The number on a link, and its hop | `WholeRate`, `FiniteLink`, `UnitStock` | **No register is named for it** | `q n²/2`, with a premise | No |
| What a charge must hold when it hops | `PortRegister` | Six addresses are there, no rule puts a charge on them | No | No |
| Coins on six ways | `PortCoin`, `JointStep` | On `Way`, not on carriers | No | Two angles are free |
| What routing can not do | `SlotMoves` (full and empty slots), `RegisterExchange.no_program` (amplitudes) | Limits | | |
| The least change of links | `FieldMoves` | Any links between any places | | Not forced |
| Steps of nodes that meet | `Exchange`, with `RegisterExchange.exchange` on addresses | On addresses of nodes and not on carriers | A meeting is (`E8Transitions.SplitRecord.record_price`) | A premise |
| One charge and its links | `PortWorld` (states, straight and bounce), `PortPrice` (cost, `tickAt`), `PortRecord` (what lasts), `FiniteWorld` (links with a top) | **No** | `q n²/2`, with a premise | No |

**Which of the constructions with a charge are in the machine?**

| Construction | Embedding in the machine | Status |
| --- | --- | --- |
| One pulse for a pair, an exchange that keeps a sum | Proved, on two banks with one full slot each (`RegisterExchange`) | Written down. Not chosen |
| `JointStep.jointAt`: the hop with its unit, one formula for each coin | None. The six ways are addresses of carriers (`PortRegister.port_carrier`), and nothing puts a charge or a number of a link there | **Candidate** |
| `PortWorld`, `PortPrice`, `PortRecord`: links with no top | None | **Candidate.** Kept for what they exclude: no finite range (`no_finite_range`), and a cost without a top that PM allows (`straight_grows`) |
| `FiniteLink`, `UnitStock`, `FiniteWorld`: links with a top | None. Routing does not turn a square (`SlotMoves.square_not_even`) | **Candidate.** Kept since they show that finite links and a moving charge go together |
| `Exchange`: nodes that meet | None. It is about nodes, and the machine is about carriers | **Candidate** |
| `ForwardStep`, the walk of the six ticks | None. The certified walk of ParticleSubstrate is another one (`WilsonRoots`, `FixedWalk`), with another speed for all directions (`OneHop.diagonal_speed`). Which is the electron's is open (ParticleSubstrate TODO) | **Candidate**, and the matter of `LightPrice` and `E8Transitions.LinkShift` |

**The shortest way from a root to an exchange of two carriers.**

| Step | Status |
| --- | --- |
| 1. A root of E8 is a relabeling of the eight carriers | Proved (`CarrierWeyl.simple_is_root`) |
| 2. It runs as a pulse on one carrier | Written down and unitary (`CarrierRootGate`). That it runs in part of a turn is a premise |
| 3. Two carriers sit in two banks at one place | Premise (`IndependentRegisters`) |
| 4. Both turn in one act, by the same root | On the registers (`RegisterExchange.root_pulse`). **That the tick does this, and not a turn of each alone, is not derived** |
| 5. Only pairs that keep their sum turn | On the registers (`exchange_realized`). It does not follow from step 4 (`carrier_exchange`). **That a pair that breaks the sum is refused is not derived** |

Steps 4 and 5 are one question: **why does a tick act on a pair, and only if the sum stays?** No new hardware answers it.

The canonical placement is ParticleSubstrate `TypedModes`: spacetime spin and walls are separate from internal carrier type and charge. Generic observation, register-hop and tensor-readout results remain in E8Action. Their physical allocation, preparation, timing and prices remain inputs; the retired internal-axis realization supplies none of them.

`IndependentRegisters`, `TensorObservation`, `RegisterPrograms` construct two
disjoint Boolean register banks with exact tensor/composed readout;
`RegisterHamiltonian` lifts any supplied Hermitian generator to occupation-dependent
register hops with unitary evolution and conservation of occupation/payload bits.
TypedModes separates spacetime spin from internal carrier coordinates. Physical observation and admission remain inputs.
TypedModes separates spacetime spin from internal carrier coordinates. Physical observation and admission remain inputs.
generator/readout, both-bank interactions, chiral charge on the zero kernel and the
exchanged reference, the four-phase clock, and joint configuration controls.
TypedModes separates spacetime spin from internal carrier coordinates. Physical observation and admission remain inputs.
is separate. These are compatible finite constructions with **supplied** banks,
amplitudes, charge and admission; they do not select or prepare them.
The downstream heavy-flip application supplies a generation address and
a two-bit record. `BranchPulseContract` gives the coherent comparison
word under rotation closure and admission of the controlled operation.
Its scheduled pulse price is separate from a comparison's expected flag
count. The downstream electric comparator uses a moved root pair as
its branch and the packet’s electric charge for the controlled kick.
The forward/reverse six-root activity ledger and the closed clock’s
idle and excursion witnesses are checked there too.
The application and its hypercharge record exclusion are in
[ParticleAction](../ParticleAction/OVERVIEW.md#node).

`PersistenceSelection`, `PersistentBackground`, `CompletionSelection` give
family-restricted selection with the real admissible family; `ReversibleStationarity`
shows closed injective updates cannot finitely prepare a stationary state.

## Spectrum, split and locality (from the former SPECTRUM map)

- `ConcreteFermion` checks the Hermitian β/γ/α Clifford algebra and the concrete
  eight-component two-wall Hamiltonian; `lineHamiltonian v δ` is the generic `H(spatial v, β, γ, δ)`,
  with `hamiltonian_eq_line` for the cubic sine model and `rest_line` at `v = 0`. The zero-momentum
  kernel is `((u0,u1,0,0),(0,0,u2,u3))`.
- `DomainWallSpectrum` cancels cross terms: `(H²−(s+δ²)I)(H²−(s+δ²+1)I) = δ²I`.
  `ConcreteSpectrum`/`SignedSpectrum`/`EnergyCounts` give the line Hamiltonian's characteristic
  polynomials and multiplicities; four kernel dimensions are **not** four species.
- `LocalUnitary`, `SplitUpdate`: unitary involutive nearest-neighbour factors.
- `WallCoin`: the on-site wall algebra (`beta8`, hop symbols, `exp(−itW)` fixes the wall zero modes).
  The tick is the aligned-root word (ParticleSubstrate `RootTick`).
- `SpatialContinuum`: branch dispersion.
- `WallDispersion`, `DiracEnergy`, `WallSeesaw`, `WallExchange`:
  exact nonzero-link masses `m₊²+m₋²=y²+2δ²`, `m₊²m₋²=δ⁴`, positive eigenstates,
  multi-flavor seesaw. `WallRanks`: eigenspace ranks from the trace
  certificates. Candidate wall-mass models: `WallEnergy` (the energy
  `√(p² + m²)` of a wall branch), `WallImpedanceModel` (the branch-energy impedance at momentum `p`),
  `WallImpedanceChoice` (zero-momentum mass ratio versus energy ratio). `Y` is the chirality-flipping (mass) term;
  whether it also carries generation mixing is open (`WallSeesaw` docstring).
- `GenerationSector`: moves on the generation labels (glue classes on the two walls). `E₈`
  translations conserve the label and keep a generation state only for `a ∈ {0, label}`
  (`glue_keeps_iff`); translation by the label swaps the walls' classes (`label_glue_swaps`), keeping the label and
  reversing the orientation (between the two conventions, not within one). Generation changes need a single-wall `D₄*`
  carrier equal to the other wall's class (`shift_keeps_iff`, `shift2_keeps_iff`).
  Built on it (generation-sector plan, done): `E8Action.GenerationOrientation` (the two encodings
  agree; `GenerationWalls`' index is the label with the orientation frozen), `ParticleConstants.GenerationDiagonal` (the
  diagonal mass is a composite: equal-class crossing plus a carrier of the label class),
  `ParticleAction.Transfer.GenerationCurrent` and `ParticleTransfer.GenerationWeak` (generation changes are a carrier plus a glue move; the
  weak vector carrier makes only the light-pair change), `GenerationParity` (within one convention
  the crossing link is one-directional, never Hermitian), and `E8Action.CyclicSeesaw` (the seesaw on
  that link: masses `δ²/|y_h|`, equal for a class-independent crossing; `det Y` the product of the
  amplitudes).
- `CarrierFlip`: an in-wall hop `−(i αⱼ + r β)/2` is a kinetic part `−(i/2) αⱼ`, which commutes
  with `Γ` (keeps chirality, no mass), plus a Wilson part `−(r/2) β`, which anticommutes with `Γ` and
  is the on-site mass operator (`hop_split`, `keep_commutes`, `flip_anticommutes`). So a carrier hop
  of amplitude `t` puts `−r t/2` in the slot of `δβ`: the premise of `E8Action.CompositeSchur`, for a
  carrier of this Wilson form. At `r = 1` the composite mass ratios are the carrier amplitude ratios.
- `ReferenceDetuning`: with a separate on-site detuning per wall, `Hw δ₁ δ₂` (`Hw_equal`: equal
  values give `hamiltonian 0 δ`), the second-wall reference background `(0, 0, a, b)` is sent to
  `δ₂ (a, b, 0, 0)` (`second_wall_action`), so it is a zero mode exactly when `δ₂ = 0`
  (`stationary_iff`); the other wall's detuning is free. If the reference persists as a stationary
  zero mode of the update the flavor fermions see, the on-site chirality flip lives only on the
  wall without the reference: the maximal wall asymmetry `ParticleConstants.LightSplit` (retired; git history) needs, from a
  structural source.
- `ReferenceWallRotation`: with `M = D_R (δ_O + cyc κ_O)` (the retired light-wire factorization), the reference-wall
  Gram matrix is `D_R (X Xᴴ) D_Rᴴ` (`left_gram`); `cyc κ (cyc κ)ᴴ` is diagonal (`cyc_gram_offdiag`), so
  each off-diagonal entry is `dᵢ (δ̄ (cyc κ)ᵢⱼ + δ conj (cyc κ)ⱼᵢ) d̄ⱼ` (`left_gram_entry`): first order
  in the carriers and scaled by `dᵢ d̄ⱼ`. The persistence rotation on the reference's wall is then about
  `|dᵢ/dⱼ| · |κ_O/δ_O|` (perturbative reading), suppressed by the label states' mass ratio.
- `DetunedWire`: the light-sector operator, `detunedWireOperator δ κ_R κ_O = diag κ_R (δ + cyc (shift κ_O))`,
  with the other wall's carriers placed by glue arithmetic on single-wall modes (`single_wall_class`:
  the move between generations `h`, `h + 1` has class `e h`; `shift κ_O h = κ_O h`, `shift_entry`; the
  vector carrier joins the heavy label to label `1`, `vector_on_heavy_edge`). `undetuned`: at `δ = 0` it
  is `UndetunedWall.undetuned_operator`; `det_detunedWireOperator`: `κ_R 0 κ_R 1 κ_R 2 (δ³ + κ_O 0 κ_O 1 κ_O 2)`.
- `SignFlip`: a sign flip `x ↦ −x` on a wall is a trivial-class glue move (`neg_class`,
  `flip_move_trivial`), keeps every generation state and its label (`flip_keeps_state`), and is no
  label change (`flip_not_label_change`).
- `NativeDetuning.generator_split` gives the centred generator for a supplied lazy involution; `gap_zero_iff` characterizes its zero gap. `coordinate_swap_axes` and `coordinate_axis_crossings` describe a separate internal-coordinate word (reference-axis crossing counts 4/0/0). Those coordinate counts are not a physical spacetime beta cadence or carrier rate.
- `WilsonPointForced`: the Wilson-`r` neighbour coefficient squares to `(r² − 1)/4` (`coeff_sq`), so
  the split update's exact local unitarity forces `|r| = 1` on every wall (`nilpotent_iff`).
- `LightLeakage`: for a symmetric gapped block with `G² = g²` (`norm_map_of_sq`), `G − E` is coercive
  (`coercive`), so a light eigenstate's gapped part is at most `v/(|g| − |E|)` (`leakage_bound`). For
  the wire: allowed leakage `L` holds once the largest flip is `≤ √(L/(1−L)) (|y| − |E|)`.
- `FiniteVertex`, `PolarizationContact`: the finite-`q` current vertex of the link Laplacian. The
  Ward identity is exact (`ward`, `leg_ward`): the conserved vertex is the midpoint vertex with each
  root weighted by `sinc(a r·q/2)`; the midpoint vertex alone misses it by `O(a²|k||q|³)`
  (`midpoint_gap`). The two-field contact term is the mixed second variation of the cosine link
  (`link_second_variation`), with its own Ward identity (`contact_ward`: it is the difference of the
  two shifted legs). Contracting bubble minus contact leaves the difference of two momentum routings
  (`bubble_sub_contact`), which cancels by a shift on the full zone but not on a cut shell.
- **Subtracted lattice polarization** (`PolarizationIngredients` … `PolarizationShellIntegral`). The
  lattice integrand `latInt` (sinc-weighted legs over `S(k) S(k + q)` minus the contact over `S(k)`,
  unit probes `e_μ`, `e_ν`) with its `q = 0` value subtracted, integrated over the continuum shell
  `lo < |k| < hi`, against the continuum's orbital term. Chain: per-root expansions in
  `x = a r·q/2` (`PolarizationTaylor`, `PolarizationSplit`), each order against the continuum
  (`PolarizationOrders`), the exact assembly `L = L₀ + Lin + Q + R` with the odd part cancelling in
  the second difference (`PolarizationAssembly`), magnitudes in the ℓ¹ size `n(w)`
  (`PolarizationMagnitudes`), the cubic rest `≤ P(1) n(q)³/n(k)⁵` (`PolarizationCubic`,
  `PolarizationShellCubic`), `|Q_lat − Q_cont| ≤ K a² n(q)²/n(k)²` (`PolarizationQDiff`,
  `PolarizationShellQ`, `PolarizationGapSizes`), the pointwise bound (`PolarizationPointwise`), the
  sharp pointwise bound `≤ 4K a² |q|² ‖k‖⁻² + 8P(1) |q|³ ‖k‖⁻⁵`
  (`shell_pointwise_sharp`; only the exact `n(q)² ≤ 4|q|²`, `n(k)² ≤ 4|k|²` conversions), the
  reflection `latInt a (−q) μ ν (−k) = latInt a q μ ν k` (`latInt_reflect`, `int_reflect`), the
  shell moments `∫|k|⁻² = π²(hi²−lo²)`, `∫|k|⁻⁵ = 2π²(1/lo−1/hi)` (`shell_inv_sq`,
  `shell_inv_five`), and integrability. Result (`shell_integral`): for `0 < lo ≤ hi`,
  `4|q| ≤ lo`, `2 a hi ≤ 1`,
  `|∫_shell (L(q) − L(0)) − (−1/3)(|q|² δ_μν − q_μ q_ν)·2π² ln(hi/lo)|
   ≤ 4K a² |q|² π²(hi²−lo²) + 16P(1) |q|³ π²(1/lo−1/hi)`, with
  `K = 271853128/3`, `P(1) = 47979504985/36` (generated by sympy, not optimized). The `q²` error is
  now exactly the numeric check's `hi² − lo²` form, with no `ln(hi/lo)`. The constants are still
  crude: at `lo = 0.02`, `hi = 0.2`, `tools/lattice_polarization_check.py` prints the proved
  `a²` bound beside the numeric difference for `a = 1, 1/2, 1/4`; the default run's numeric
  coefficient is `C ≈ 1.37`, and the proof/numeric ratio is `2.6×10⁹` at every spacing (both scale
  as `a²`; the `|q|³` term does not scale with `a` and is removed by the Richardson step). `K` and `P(1)` are unchanged by the sharpening; a reduction to `K ≲ 10³` needs a
  structural rewrite of the `Q_diff`/`fb` assembly (separate `S`/`S_c` bands and cancellation
  before the triangle inequalities), not a local constant change. Scope: the momentum integral is
  the continuum shell, not the Brillouin-zone sum; the bound is component-wise.
- `InertiaCertificate`, `InertiaCongruence`, `WilsonCertificate`: the inertia certificate for the
  winding witness. A strictly row-dominant Hermitian `B` has as many negative modes as negative
  diagonal entries (`negCount_eq_sign_count`: deform the off-diagonal part to zero, Gershgorin keeps
  it invertible, `InertiaStability` keeps the count). Sylvester's law: `negCount (Qᴴ A Q) = negCount A`
  for invertible `A`, `Q` (`negCount_congruence`: the pencil `1 + z(Q − 1)` is singular at finitely
  many `z ∈ ℂ`, whose complement is connected). So `wilson_certificate`: if `B = Qᴴ H Q` is strictly
  row-dominant, then `H` is invertible and its negative count is the sign count of `B`'s diagonal;
  `row_gap_of_squared_error` certifies the rows from one Frobenius bound. No Gram estimate on `Q` is
  needed.
- `TorusWilson`: the Wilson kernel on the `L⁴` torus for any site hops and link values,
  `D = (4r − M)·1 + Σ_μ (T_μ ⊗ −½(r − γ_μ) + T_μᴴ ⊗ −½(r + γ_μ))`, `H = (1 ⊗ γ₅) D`, is Hermitian for
  Hermitian `γ`, `γ₅` with `γ₅` anticommuting (`wilsonH_hermitian`, by Kronecker algebra). The
  certificate script's gammas are the library's: `γⱼ = i β αⱼ`, `γ₃ = β`, `γ₀γ₁γ₂γ₃ = Γ`
  (`script_gamma0_eq` … `script_gamma5_eq`), so its kernel is Hermitian for any links
  (`script_kernel_hermitian`).
- `TorusFlux`: the certificate script's link phases (`phase`, its `phases` formula over `ℚ`) carry
  the stated constant field: at `L = 3`, `(n₁₂, n₃₄) = (1, −1)`, every plaquette in the `(0,1)` plane
  carries `1/9`, in the `(2,3)` plane `−1/9`, elsewhere `0`, mod `1` (`plaquette_flux`; topological
  charge `−1`), and the trivial history none (`plaquette_flux_trivial`).
- `ZeroModeCoupling`: the inter-sector hop `−β(r+Γ)/2` splits into `β(1+Γ)`, which annihilates the
  zero modes (`wilson_kills`), and `β(1−Γ)`, which joins them (`off_wilson_joins`); the direct
  zero-mode coupling is `(r − 1)·βx` (`zero_mode_element`), zero at the Wilson point. A direct
  (non-seesaw) mass is a departure from `r = 1`, the two-slice wall's residual mass.
- `LocalIsometricDynamics`: the finite-stencil full-label completion
  `E U E† + I − E E†` (unitary on all labels, same readout, no extra labels).

## Gauge, Yang–Mills and limits

**Colour overhead bound without an area law.** `GaugePriceScale` fixes the gauge price scale
`β = 1/2` on `Re tr(1 − U)` (`β_W = N/2`). The earlier named lattice input for a Wilson-loop area
law is retired: the plain surface-counting bound has character activity `u = 0.093` and growth
about `20`, so `u · 20 ≈ 1.9 > 1` (`tools/area_law_surface_count.py`), and it does not prove the
input. The colour overhead used downstream is instead derived from the flux floor:
`ParticleAction.ColourConfinement.fluxFloor = η/Δ` per flux link per tick, and
`PersistenceMechanics.FluxShells.shells_cost` charges every shell around an isolated colour
source. Costs are event counts, never negative. This is a lower bound (a floor per flux link);
with the trivial per-triangle ceiling `0 ≤ Re tr(1 − U) ≤ 2N` (`LatticeGibbs.wilson_bounds`) it
brackets the overhead, but no string tension or upper bound on a composite's colour overhead
follows. No Lean result consumed the retired input. The Wilson-loop area law and the gauge mass
gap remain open mathematical questions (TODO), not named premises.

`GeometricGauge`, `ReciprocalLinks`, `ReciprocalReflection` give the geometric
configuration-space gauge action and Gibbs invariance, with one reciprocal-link
measure that is gauge invariant and site-reflection positive. `LatticeGibbs`,
`LatticeGibbsU1`, `UnitaryHaar` and `SpecialUnitaryHaar` give the finite-volume
Euclidean probability measures for `U(1)`, `U(N)` and `SU(N)` links.
`TransportExistence` constructs global unitary transport from a continuous skew
connection; `CompositionalTransport` derives the ODE and classical limit from
conserving single-hop updates; `NativePacketUpdate` proves those contracts for the
native E8 packet subsystem. `UniformGaugeAction`, `IntegratedGaugeAction`,
`IntegratedScalarAction`, `LatticeSiteAction`, `ClassicalYangMills` give the
site-sum-to-integral limits on a box under explicit regularity.
`QuotientClosure.gibbs_quotient_invariant` proves gauge invariance descends to any
measurable edge-identification quotient compatible with the action.

**The gap half** (modules in [`MassGap/`](MassGap/README.md), namespace `E8Action.MassGap`). `DefectGap` reads Paper I's distinction cost (one transition per boundary
edge, `E8Substrate.Distinctions.cost_per_cut_edge`) on any finite connected site graph:
`cost_eq_zero_iff` (zero cost exactly on the uniform configurations, the vacuum and its Closure
relabeling), `cost_ge_one` / `gap_uniform_in_volume` (every excitation costs at least one
transition, with the constant independent of the number of sites), `survival_excited` (weight
`≤ p` at hazard-form survival `p` per transition), and `transfer_contracts_excitations` /
`transfer_fixes_vacuum` (the diagonal transfer is the identity on the vacuum and shrinks the
excited sector by `p` in `ℓ²`; decay rate `≥ −log p` per tick, uniform in volume), and
`cost_le_of_defect_subset` (a defect confined to a region `Λ` has cost bounded by the adjacent
pairs touching `Λ` — *local defects cost locally*, the first step of the locality argument).
`GapStability` gives the quadratic-form version under a perturbation `W` with `|W v| ≤ ε‖v‖²`:
`excited_lower`, `vacuum_upper`, `gap_stable` (separation `≥ m − 2ε`), and `gap_pos`
(`ε < m/2`); `DefectGap.gap_survives_offdiagonal` instantiates this at the PM gap `m = 1` (so the
condition is `ε < 1/2`). At `p = exp(−β)` the survival weight is the Gibbs density
`exp(−β·cost)` (`survival_eq_gibbs`, the same as `LatticeGibbs.weight`), so the per-tick gap is
the coupling (`gap_eq_coupling`). This is a gap for PM's diagonal cost, not for the continuum quantum
theory: for a lattice gauge transfer matrix `ε` is extensive, so it is volume-uniform only when
the off-diagonal part is bounded uniformly in volume. This diagonal half is *complementary* to the
linearized Hessian/Schur gap of the retired cubic split (git history).

**The substrate gap (closed).** `MassGap/` proves a volume-uniform mass gap for PM's distinction
substrate, carrying the contour route to the end. The PM history sum is a contour polymer gas (`ContourGas`, `HistorySum`). On the
open-time slab it is a transfer-matrix product (`TransferSlab.slab_transfer`), and even parity
observables are sign twists of that gas (`SlabObservables.corr_eq_Z`). A time-decaying
supersolution gives Euclidean clustering (`SlabClustering`), and the spectral assembly
(`SpectralBounds`, `Walsh`, `GapFromCorrelation`) gives `SlabGap.slab_gap`: in the flip-even
sector of `T²` the top eigenvalue `Λ` is simple and every other eigenvalue is `≤ μ² Λ`,
uniformly in volume; with `μ = √q` the bound is `≤ q Λ` (`SlabGap.slab_gap_explicit`, degree
bound proved in `SlabDegree`); on a cubic box with `q = e^{−β}` the mass is `≥ β/2` per tick
(`CubicBox.box_transfer_gap`). Scope: this is the distinction substrate. The gauge layer is a separate
continuous field (`NativePacketRouting.pure_permutation_refinement_trivial`; Wilson cost, group and
`β` not derived), so its gap is the quantum Yang–Mills problem in the scope note below.

**Yang–Mills scope.** This branch is a test of persistence mechanics, not a
construction of Yang–Mills theory. Its deliverable is the classical continuum
limit plus the finite-volume Euclidean setup (Gibbs measure, gauge invariance,
site-reflection positivity). The Clay-level items — infinite volume, the
renormalized continuum, full O(4) restoration, Osterwalder–Schrader
reconstruction, the mass gap and nontriviality — are the general
quantum-Yang–Mills problem, not PM-specific consequences, and are out of scope
here. The remaining PM-specific inputs are the two `NativePacketUpdate`
controls/admission premises and the selection of group, representation and β.

## Established results

- **States and observation:** native representation, dependent-sector observation
TypedModes separates spacetime spin from internal carrier coordinates. Physical observation and admission remain inputs.
  modes.
- **Completion selection:** `LocalIsometricDynamics` (finite-support on-site completion, unitary on
  all labels, same stencil); `CompletionSelection` (persistence selects it:
  `most_persistent_completion`, `selected_is_identity`).
- Admit the occupied typed sector and its supplied observation; derive its event schedule and price.
  `HomogeneousRouting`), stationary preparation (`PersistentBackground`, `ReversibleStationarity`),
  unboundedness from persistence (`HomogeneousRouting.forever_iff_open`, `forever_needs_infinite`);
  boundary results `ReferenceSourceBoundary`, `PrimitiveRecordBoundary.cannot_prepare`;
  `ReferenceSelection` (the reference is selected, not prepared; per-tick ledger).
- Admit the occupied typed sector and its supplied observation; derive its event schedule and price.
- **Gauge transport and OS:** `CompositionalTransport`, `NativePacketUpdate`, `GeometricGauge`,
  `ReciprocalReflection`, `OsterwalderSchrader` (OS semi-inner-product, `os_cauchy_schwarz`), the
  assembled OS quotient (`osCore_normSq_eq`, `mem_osNullSubmodule_iff`, `quotientForm`,
  `quotientInnerProductSpace`), `QuotientClosure.gibbs_quotient_invariant`; per-step maintenance in
  PM-4; its physical event/rate identification remains open.
- **Gap:** `DefectGap`, `GapStability`, and the substrate gap `MassGap.SlabGap.slab_gap_explicit`
  (mass `≥ β/2` per tick, `CubicBox.box_transfer_gap`). The gauge layer is a separate continuous field
  (`NativePacketRouting.pure_permutation_refinement_trivial`); its gap is the quantum Yang–Mills
  problem (out of scope, below).
- **Limits:** `UniformGaugeAction`, `IntegratedGaugeAction`,
  `IntegratedScalarAction`, `ClassicalYangMills`, `LatticeSiteAction`, `LatticeToContinuum`.
- **Chirality and weak structure:** `projector_unique_on_kernel`, `projector_eq_fromBlocks_PL`,
  `WeakCurrentBridge`, `ReferenceStabilizer.electroweak_stabilizer`.
- **Confined carrier (for the hadrons):** `ConfinedCarrier` (two-slice Hermiticity, the wall
  preserves `Σ_z`, `α₁, α₂` anticommute with it, `axisStep_unitary`, and the fixed-input status
  table: single free carrier `(5/3)⟨Σ_z⟩ = 1.377`, `+8%`, with the rejected fits), `ConfinedWalk`
  (`cube_axisStep_unitary`: the walk on the `3×3×3` cube is unitary for every tick),
  `MinimalCube`; numerics in `tools/confined_carrier.py`, `tools/confined_walk.py` (hard wall from
  the identity completion; small tick forced by isotropy). The ground mode's rms
  radius `ρ = 1.3535970…` sites is certified with exact and interval arithmetic
  (`tools/carrier_rms_certificate.py`; Lean proof deferred). The on-site `Σ_z` has unit
  spin normalization for free axial motion (`tools/axial_ward.py`), and it is the weak axial current
  (`ConfinedAxialCurrent`).
- **Flat links:** `FlatPersistence.flat_iff` (zero loop cost iff every holonomy is `1`).
- **Running:** `RunningResponse` (spin `(2s)²` and orbital `−1/3` from the substrate response);
  `ContactRunning` + `ContactFierz` (the weak contact's coefficient `(3/2)(1 + 2Q̄)` from the Ward
  combination and the `16`/`4` Dirac identities, proved on the Weyl blocks via `triple_blk`).
- **States, statistics and readout (B.1):** `ReadoutRule` (an additive, basis-invariant,
  monotone readout weight is `r²`: `born`), `ClassAdmission` (all three glue classes admitted),
  `CarrierStatistics` (exchange is a relative full turn, `−1`; antisymmetry and exclusion).
  `Entanglement` (that sign makes two carriers in one mode a singlet, `shared_mode`; no signalling;
  the pair reaches `2√2` where a shared record reaches at most `2`).
  `DistinctionEvents` (Pauli coincidence of identical carriers: electrons, `pairs_split`,
  `electronEvents_eq` (Hund); nucleon links and the orientation orbit read downstream in PMAtoms
  `IsospinLedger` and HadronAction `HadronForm`). `PairSpin` (a composite's spin pattern, pair by pair,
  any pair: `pairUnits` `Σσᵢ·σⱼ`, `alignedPairs`; π `−3`, ρ `+1`, N `−3`, Δ `+3`; one flip is `4`
  units; `delta_minus_nucleon` `3/2` flips, `rho_minus_pion` one). `PairSubRecord` (an aligned pair
  holds its orientation on every colour state exchange allows, `quarkPairStates` `3`,
  `quarkAntiquarkPairStates` `9`, `singletPairStates` `1`; `held_on_all_colours` accepts every
  colour-blind candidate, with `quark_pair_held_on_three` and `quark_antiquark_held_on_nine`;
  `held_states_need_levels` forces N levels for N ≥ 2 held states, with `meson_needs_nine`,
  `baryon_needs_three`, and `singlet_pair_contact` for one state; these are conditional
  marginal encoding bounds, not independence of overlapping pair records; a line per level is
  reserved capacity, while `flipPrice` retains the unproved product occupation reading;
  `baryon_flip` 3 lines, `meson_flip` 9, `delta_minus_nucleon_lines` `9/2`; hadron rows in
  HadronConstants `SpinFlip`). ParticleConstants-row drift/line-count candidates fail the meson and baryon
  comparisons (`tools/spin_level_occupancy.py`); the orientation demand and service law are missing.
  `PairSpin.alignedPairs` is the canonical triplet-projector sum; its sharp value does not
  construct classical pair records or disjoint service requests.
- **Colour inside a hadron:** `ColourSinglet` (the three-carrier singlet has zero mean colour
  source), with `FlatPersistence`: no colour field on spin at leading order.
- **Loop normalization:** `LoopMeasure` (the 4D measure gives `(α/4π)ln(M²/μ²)`), used by
  `ContactRunning` with the orientation sign. `LeadingLog` derives it on the substrate: the
  self-energy's `½` (so `W = −1`) is the D₄ direction average, not a Feynman parameter
  (`averaged_propagator`, `self_energy_weight`); the link Laplacian's symbol is `|k|²` up to
  `a²|k|⁴/12` (`symbol_gap`); and the D₄ shell `μ < |k| < M` gives `ln(M/μ)/(8π²)` per
  `d⁴k/(2π)⁴` up to `a²(M² − μ²)/(24π²)` (`leading_log`). `PolarizationAverage`: in momentum
  space the vacuum polarization's orbital `−1/3` is the D₄ second and fourth moments
  (`orbital_third`, transverse because D₄ is isotropic to fourth order); the substrate vertex
  `∂symbol` is `2k` up to `O(a²|k|³)` (`vertex_gap`); `running_unit` gives `b₀/(2π)`'s `2π`. `ShellMoments`: the continuum shell's
  angular moments are the D₄ roots' (reflections and polarization give `C = L/4`, `A = L/8`),
  so the shell integral of the polarization integrand is its root average times `∫|k|⁻⁴`
  (`shell_eq_root_average`) and equals `−(1/3)(q²δ − qq)·2π² ln(M/μ)` (`shell_orbital`). `PolarizationRemainder`: the full
  continuum integrand minus its `q`-independent part integrates over the window `2|q| ≤ μ` to that
  orbital term up to `500|q|³/μ · 2π² ln(M/μ)` (`polarization_window`; pointwise
  `scalar_remainder`).
- **Event pricing and admission:** `EventCoupling` (event price to stiffness and coupling;
  E8Constants cites it directly), `ClockLedger` (a factor costs its flags; the clock `2·toll·m` per tick),
  `Admission` (the admission rule: unitary, local and priced).
- **Lattice kernels:** `CoulombKernel`, `LatticeGreen3D`, `CubeGreen3` (exact `3×3×3` Green
  function).

## Interpretation boundaries (what is *not* selected)

Build success certifies the conditional statements, not physical identification.
Not selected by these theorems: the physical generator/representation, state/readout
contract, carrier/spinor/gauge identification, link/occupied branches and statistics,
bank/occupancy preparation, gate admission, clock calibration, primitive event
tariffs, the current/mediator and decay measure, and the quantum continuum measure /
Lorentzian limit. The V−A projector `P_L` and the su(2) doublet algebra are proved
algebra; `ChiralityConvention.projector_unique_on_kernel` shows the projector is
forced on the zero kernel by the reference; attaching it to the weak interaction is derived
(`E8Constants.WeakUniform`), and `ChiralLightBand` extends it to the light band through first
order in `k`.

## Ownership / downstream boundary

Paper II supplies **generic** dynamics and imports no later paper. Paper III owns
packet representations, sector/resource ownership and constants; Paper IV owns
flavor/mass applications; Paper V owns decay/phase-space/lifetime; Paper VI owns
cosmology. Moving a generic proof upstream does not move an application's physical
identification assumptions. Paper IV's `WeakCurrentBridge` reuses
`WeakVertex.PL` and `VATrace.L_eq` to identify the native flavor-current chiral
projector with `P_L`; the flavor generator and mediator remain Paper IV inputs.

## Verification

Run `./build.sh E8Action` and `./build.sh audit`. No Paper III–VI imports; permitted axioms `propext`, `Classical.choice`, `Quot.sound`.

## Results of the 2026-11-16 review (the wire)

- **Carrier placement.** The light mass's right factor acts on the other wall's single-wall modes; the
  move between generations `h`, `h + 1` changes the class by `e h` (`ParticleConstants.GenerationDiagonal.single_wall_class`). This
  fixes the placement (`DetunedWire.shift`). A 2026-11 "correction" that used `ParticleAction.Transfer.GenerationCurrent`'s carrier
  `e (h − 1)` (a two-wall label change with a glue move on both walls) mixed two state spaces and was
  withdrawn along with the light-pair placement, GST relation, margins and second-ratio fits.
- **The weak refresh keeps the label** (`SignFlip`; `ParticleAction.Transfer.RefreshLabel`).
- **The wire's inputs, tested by persistence.** (a) One `δ_O` per wall: forced in size (one `β` event
  per wall; `β` is an involution on every class). Per class `β` fixes `0`, `4`, `0` of the `8` carriers
  (classes `0`, `1`, `2`), so the eigenbasis differs by class, not the magnitude. (b) `|κ(s)| = |κ(c)|`:
  forced by native intertwining (`CarrierWeyl.intertwining`; `ReferenceLegSymmetry.flag_conj` excludes a
  reference-readout leg asymmetry). (c) The other wall's vector amplitude: a choice; a physical value is supplied by the carrier model.
- **Why the wire is odd** (`FullCarrierIdentification`): carrier permutations fix the even uniform mode,
  and anticommuting generators cannot share a fixed mode, so the Dirac structure lives on the odd
  sector. The odd modes are the wire's spinor components, so protocol identity (and the doublet sign) is a
  separate register (`ColourRegister`; ParticleAction OVERVIEW, "Protocols are not wire modes").
- Admit the occupied typed sector and its supplied observation; derive its event schedule and price.
  carry separate on-site flips on the two walls.
- **Excluded or withdrawn** (details in git history): the up protocol's undetuned heavy entry (built on
  the withdrawn placement); an on-site term on the reference wall's heavy row (`13×`); economy-minimal
  `δ_O` (a crossover, not a point); reference-readout leg prices as an `s/c` asymmetry.

## Protocol register checks

- On the wire the maintained reference is `ChiralityConvention.physicalBackground`, a vector of the
  wire's sites, so it is antipode-odd, and maintenance acting on the wire is blind to the doublet sign
  (`ParticleAction.ProtocolReadout.odd_reference_no_split`).
- Protocol identity is a separate register (`ColourRegister`). The only maintenance that addresses
  weak partners separately is the payload ledger (`RefreshMap.payload_visit`, one row per channel), with
  uniform weights (`GaugeLedgers`: `η` per payload); the per-channel quantities that differ between
  partners are the carried charges (`Y_R`, `Q`). With the flip on the common resonance
  (`OtherWallStationary`), the protocols differ through a heavy-label weight, which signed `Y_R` orders
  as the data do (electron, down, up).

The shared domain-wall algebra (`WallRest.directed_generator`) proves the
conditional generator R*(A+A-adjoint)+delta*beta8 = R*H(0,beta,gamma,delta/R).
For positive R its light gap has leading value delta²/R. The directed link
has rank-four projector support, but generator 6 fixes each E8 orbit seed
and exchanges A with A-adjoint. Thus this local link does not descend to
the existing covariant root family without a further directed-pair action.

## Shared mass-physics ownership

| Module | Canonical results | Boundary |
| --- | --- | --- |
| CyclicSpectrum | `cycle_spectrum`, `cycle_phases`, `cycle_phase_lower`, `cycle_gap_attained` | Generic cyclic-shift spectrum; no chosen clock or occupied mode. |
| SectorBudget | `energy`, `lattice_time_dilation`, `rate_antitone_central`, `principal_zone_counterexample`, `sector_cKf`, `sector_response_budget` | Existing two-stream dispersion and explicit billing/response premises. ParticleAction supplies only its clock-capacity instance. |
| WallRest | `hamiltonian_covariant`, `domainLink`, `directed_projector`, `directed_rank`, `light_eigenvalue`, `directed_generator`, `directed_seesaw_bounds` | Reuses DomainWallSpectrum, DetuningGap, WallDispersion and WallSeesaw; no E8 seeds, physical detuning or flavor link is selected. |

ParticleSubstrate imports these results. Its remaining wall theorems instantiate the actual
E8 spin cover, root stabilizers and orbit rates; they do not duplicate the
mass spectrum. Its directed-root covariance obstruction remains open input
to a physical sector, not an assumption removed by this source reorganization.

## Flip schedules priced by reads

| Question | Result | Lean entry point and contract |
| --- | --- | --- |
| Read price | An occurring read has positive price with positive occurrence probability and unit toll. No rate is set here. | E8Action `PersistenceSelection.event_price_pos`. The same execution-count rule underlies E8Constants `VevEntry.economy_one_insertion`. |
| Shared implementation | An accessible shared schedule is strictly cheaper than a nonempty conditioned-read schedule when their non-read bill is the same. | `shared_strictly_cheaper`. A zero-event schedule has no strict read saving. The internal read execution is a pricing contract, not inferred from a diagonal operator. |
| Economy | Positive survival hazard selects exactly that read minimum. | `persistence_selects_reads`; reuse `RefreshSchedule.strict_if_extra` and `PersistenceSelection.survival_strictAnti`. |
| Limits | Positive read price alone does not order different non-read bills. | `total_cost_threshold`, `other_cost_counterexample`. Spectrum feasibility, carriers, event slots and other costs remain inputs. |
| Colour | Controls must have equal weights along each colour orbit. This does not force a common lepton/colour or up/down flip. | E8Constants `ColourWallCrossing.weighted_equivariant_iff`. |

The conjugate up-type link (`SectorLinks.standard_links`) may require a different
flip or orientation. This is an open event-law question, not a conclusion of the
read-count selection theorem.

## Mass currency

| Result | Lean | Boundary |
| --- | --- | --- |
| Exact event conversion | `MassCurrency.energy_events` | Delta times the one-tick vacuum-relative principal phase. Physical tick duration, vacuum and factor order are inputs. |
| Unwrapped energy | `principal_energy_events` | Requires energy difference in the positive principal branch. |
| Full-wall light branch | `domain_wall_events`, `exact_gap_not_leading` | The exact gap uses the same units but is not identically delta squared or the effective flavor singular spectrum. |
| Economy kernel | `kernel_currency`, `zero_principal_is_minimum` | A coherent zero remains fixed at every time and has zero event mass, distinct from the priced unit event. |

## Shared node lemmas

`KronReduction`, `ReferenceNode` and `NodeAmplitude` stay here: E8Action modules
(`UndetunedWall`, `ReferenceNodeBoundary`, `PersistenceSelections`) use them. The transfer
lemmas downstream libraries read (`NodeElimination`, `ReferenceRouting`, wall transfer and its
phase, transfer rates) are in [E8Transfer](../E8Transfer/OVERVIEW.md). These lemmas select no
Hamiltonian carrier rate or wall-restoring execution.

## Mass-unit fork

`MassCurrency.line_events_le` bounds a single line by pi*Delta events;
`single_line_unit_obstruction` excludes a heavier same-unit state on that line.
The Economy first-order zero stays zero (`zero_and_line_capacity`,
`kernel_currency`). The downstream `LineCount.event_unit_fork` keeps two
resolutions explicit: a smaller next-order electron unit on one line, or
multiple additive lines when the electron is one event. Neither is selected.
The unsuppressed link/VEV scale is a separate unit candidate in SCOPE.

## Texture zero and first-generation mixing

| Result | Lean | Limit |
| --- | --- | --- |
| Exact two-state eigenvectors | `TextureZero.eigenvectors`, `hermitian`, `root_data` | H has entries (0,epsilon;epsilon,M), in a supplied zero-mode basis. The light eigenvalue is negative; its physical mass is its magnitude. |
| Bounded onset | `epsilon_error` | For M>0 and epsilon>=0, 0<=epsilon^2/M-mLight<=epsilon^4/M^3 and 0<=epsilon/M-theta<=2epsilon^3/M^3. A sign rephasing treats negative real epsilon. These are generator energies; phase-event conversion remains `MassCurrency`. |
| GST | `tangent_mass_ratio`, `inverse_ratio`, `gst_unperturbed_error` | tan(theta)^2=mLight/mHeavy exactly for the perturbed heavy eigenvalue. With unperturbed M the normalized error is at most (epsilon/M)^4. |
| Three-state block | `three_state_zero`, `three_state_eigenvectors`, `ordered_three_masses`, `transport_frame` | Requires a decoupled spectator and an admitted texture frame. Its ordering is explicit. |
| Counterexample to determinant-only inference | `arbitrary_basis_linear` | The Hermitian all-ones two-state matrix has determinant zero, but a symmetric off-diagonal epsilon gives eigenvalue -epsilon. Economy's zero alone does not select a GST perturbation. |

The charged-current identification is downstream and conditional. In particular
`ReferenceWallRotation` proves exact Gram-entry factors; its small-angle hierarchy
estimate is a prose reading, not a Lean bound selecting a zero up rotation.

## Generation-loop mass reading

The determinant/deficit reading is now in
[ParticleConstants](../ParticleConstants/OVERVIEW.md#critical-generation-loop-determinant-margin-and-the-deficit).
Generic wall, Schur and response algebra stays here.

## Generation chain

| This library supplies | Takes from below | Used above | If a result fails |
| --- | --- | --- | --- |
| Key-parametric identity/encoding and generic wall, Schur, response and spectrum algebra | E8Substrate.GenerationKeys; Channels | ParticleSubstrate and E8Constants for algebra; ParticleConstants for mass readings; ParticleTransfer for currents | Check the generic input hypotheses. Do not add a clock/key/family premise here. |

The generic wall algebra here takes symbolic coefficients, not clock keys or family names.
(The light-spectrum / carrier-ratio mass route was retired 2026-12-17; git history.) ParticleConstants supplies generation mass
readings; ParticleSubstrate and ParticleAction consume the generic bounds without an upward import.
Modules that stay here because ParticleSubstrate, E8Constants or ParticleAction import them: Generations,
GenerationEncoding, GenerationLabel, GenerationSector, GenerationWalls,
GenerationOrientation, GenerationParity, GenerationHistory (identity and encoding);
InterWallDiagonal, CyclicSeesaw, CompositeSchur, LightLeakage,
ZeroModeCoupling, ReferenceDetuning, ChiralLightBand, DetunedWire,
ReferenceWallRotation, UndetunedWall (generic algebra).
Their generation-mass readings live in ParticleConstants.

## Premise audit

A = PM rule or definition, B = proved substrate result, D = comparison convention (moved to SCOPE "Outside comparisons"), E = open choice. Numbers are SCOPE lines at baseline `97c61b17`. Each library keeps its own rows; open (E) rows are also in its TODO.
Summary and the recurring question: [E8Constants OVERVIEW](../E8Constants/OVERVIEW.md#premise-audit).

| SCOPE | Group and subject | Class | Evidence and remaining choice |
|---|---|---|---|
| 53 | Clock · receiver tick | E | `ClockRing.least_site_advance` selects one root for phase alone. It does not decide if a packet job needs more work. |
| 55 | Clock · aligned D4 step | B | `ClockAlignment.clockAxisRoots_counts`, `AxisHop.two_epsAxis_reads` for the displayed placement. |
| 63 | Units · external particle names | D | `NativeExternal` supplies states. Identifying a detector species is downstream. |
| 77 | Units · phase billing | E | Event counts need a phase-bearing operation and an occupied mode. SI conversion is D. |
| 102 | Units · coherent rest | E | `MassCurrency.principal_energy_events` needs a vacuum, ordered evolution and winding branch. |
| 104 | Transfer · GST comparison | D | `TextureZero.arbitrary_basis_linear` limits the texture test. Reading a down angle as Cabibbo is downstream. |

## Closed electrostatics and the probe

`NeutralInverse.solvable_iff` (namespace `CoulombKernel`) gives exactly the balanced sources. The real Laplacian preserves the mean-zero space. Connectedness kills its remaining kernel, finite dimension gives surjectivity, and reciprocity gives a symmetric normalized inverse (`kernel_exists`). The existing uniqueness proof applies unchanged.

`DipoleProbe` uses +1 and −1 at sites a,b. The potential is g²(G·a − G·b). The double sum over ordered edges has coefficient 1/(4g²). Removing diagonal self work leaves −g²G(a,b). Thus the attractive coefficient for tail L is g²L. `CubicGreenTail` supplies the bulk input `axis_green_tail`: with `cubicGreen x = ∫_0^∞ ∏ᵢ heat1 t (xᵢ) dt` and `axisGreen n = cubicGreen (n,0,0)`, one has `n * axisGreen n → 1/(4π)`. `TorusGreenTail` bounds the periodic mean-zero correction on a finite torus: `torusGreen_sub_cubicGreen_bound` gives `|torusGreen L x - cubicGreen x| ≤ C/L` on the box `|x_i| ≤ L/4`, and `torus_green_axis_tail` / `torus_green_axis_error_ratio_bound` / `torus_green_axis_scaled_error_tendsto_zero` apply it along the axis for separations with `r/L → 0`. The cubic geometry and unit spacing remain hypotheses. See SCOPE **Static dipole readout** and **Infrared Green tail**.

`FoundationInstances` supplies the four in-scope inhabitability checks. The one-site generator, zero operator spinors, one-site slab and direct vacuum paths are witnesses only. The slab has no nontrivial closed walk. None certifies a macroscopic gap.
