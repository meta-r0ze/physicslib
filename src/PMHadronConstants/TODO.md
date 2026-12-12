# PMHadronConstants — open work

## Common colour read scale μ*

`ReadoutScale` reads the colour rows as MS-bar masses `m_q(μ*)` at one common scale. With the E8
`α_s` and PDG masses the rows sit at `μ ≈ 2.61 (s), 2.56 (c), 2.38 (b) GeV`; that is a check, not an
input. Derive `μ*` on E8 (it is not where the E8 `α_s` reaches the lattice `1/π`,
`tools/cube_coupling_running.py`: that is `1.76` GeV). `StrongDressing.h_bounds` carries
`μ* ∈ [m_τ, bottomRow]`; the five-loop coefficient `c5 ∈ [0, 566]` is the other open model input.
Module: `StrongDressing`.

## Two currencies for Toll and Margin

The nucleon rests use the substrate cell terms (`Units`, via `PMSubstrate.tollTerm`,
`PMSubstrate.marginTerm`); FC's rows use the per-leg reflection series `a/(1−a)` and `margin P`.
Find the conversion or the reason they differ. Modules: `Units`, `TollGovernor`.

## One label for `Δ²`

`PMSubstrate.PersistenceCounts` calls the one-cycle cone "Margin's `Δ²`"; FC and this library read a
held region as Capacity. This is a substrate question; decide it there. Module: `Units`.

## One unit shared over rows

The 14 channels and both shares are derived (`ChannelShares`). Open readings: why the pion's rest
carries one unit share, why the K⁰'s carries `−χ` half-turn shares (`χ` legs?). The proton's
`1/D` is already `SingletReference`.

## Line-carrier admission

`StrangeCarrier`: derive the line carrier's occupation of PMConstants `CarrierDirectionRegister`;
the register's cardinality alone is not a mass or a refresh duty. Module: `StrangeCarrier`.
