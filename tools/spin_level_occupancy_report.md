# Held-pair spin occupation: bounded forcing repaired; occupation law remains open

Research date: 2026-12-12. Repository: `/Users/kate/git/PM/physicslib`, branch `main`.
The numerical comparisons are the task's frozen comparison set, not a new data evaluation.

## Result

Part 0 has a tier-bounded Lean repair. Part 1 has no replacement occupation law: none of the nine tested readings survives the meson and baryon comparisons, and the pillars do not supply the held orientation's update or demand. The existing `flipPrice` product is retained as an explicitly unproved reading. No experimental mass was used to choose a coefficient, exponent, threshold, or per-row rule.

The strongest structural finding is conditional but exact: a universal additive light–strange pair price, with the existing spin weights and no other spin-dependent term, forces **Σ*−Σ = Ξ*−Ξ**. The frozen comparisons are 191.43 and 215.12 MeV. Thus changing a pair's scalar dilution factor alone cannot solve the full task.

## (a) Part 0: finite-tier forcing

The old `SupportedDisplaceable` hypothesis is impossible for every composite: at `topTier x + 1`, `admitted` is empty, while the unit coordinate is still eligible. The old theorem was therefore vacuous.

`ParticleConstants.RegulationForcing.forced_fresh_bounded` now requires

```
∀ m, m ≤ n → eligible dim held m ⊆ admitted m
```

rather than global admission. The proof needs coverage only at the target tier and at earlier tiers (to rule out delayed fresh coordinates). The existing full-tier `forced_fresh` specializes this single proof, preserving its callers.

`ClosedHold.admitted_covers` proves coverage for `n ≤ topTier x` directly from the specified admitted support and `heldDim x n = n`. `regulates_forced` composes the bounds at each earlier tier. Its only remaining named persistence premise is `TierPersistence`; `closed_regulates_boundary` supplies tier 2 from `Closes`, and `open_regulates_configuration` supplies tier 1 from its negation. No global displacement hypothesis remains in these composite theorems.

**Physical boundary of the repair.** `no_flux_admissible` proves `ImpedanceMatching.Admissible 0 reserve source load` when reserve is nonnegative. It contains no coordinate, displacement law, or `Closes` hypothesis. It cannot derive independent boundary displacements or the physical identification of `Closes` with an owned sphere. Bounded coverage is proved for the defined support; it is not a new theorem deriving noise from zero flux. HadronsSubstrate TODO §2 therefore retains/restores **Closed hold reading** for this physical identification. The bounded algebra itself is repaired.

A separate Lean check verifies both the impossibility of the old hypothesis and an explicit witness of `TierPersistence` for the defined composite regulation, establishing that the repaired statement is usable without inconsistent premises. Axiom checks of the new forcing and composite specialization use only `propext`, `Classical.choice`, and `Quot.sound`.

## (b) Candidate rules and their pillar arguments

Use the FC row `R_q`, proposed per-tick demand `θ_q = R_q/Δ`, and a line budget `π`. Let

```
a = min(θ_i, θ_j), b = max(θ_i, θ_j)
k_q = max(1, ceil(θ_q/π))
k_min = min(k_i,k_j), k_max = max(k_i,k_j)
```

Every candidate below is a **conditional reading**, not a theorem of the pillars. Reservation is 9 lines for a meson flip, 3 for a baryon pair flip. A proposed fraction `f` prices a flip as `states × line × f`.

| Table column | Proposed occupied fraction | Pillar argument being tested; extra assumption |
|---|---|---|
| ratio | `a/b` | Capacity and Map: a common orientation follows the faster drift and the slower demand supplies service; assumes service is proportional to the slower demand and its duty fraction is occupation. |
| reverse | `min(1,b/a) = 1` | Reverse the service/drift assignment and cap occupation at reservation. Assumes the same rate-to-occupation conversion; positive demands make every pair full. |
| fast | `min(1,π/b)` | A one-line orientation budget diluted by the faster record's demand. Assumes a serial bottleneck shared across that aggregate demand. |
| slow | `min(1,π/a)` | Put the slower record in control of dilution. Assumes that record sets the common refresh duty. |
| product | `min(1,π/θ_i) min(1,π/θ_j)` | Two independently diluted refresh duties. Assumes independent service gates and a product rule; neither is supplied by Capacity. |
| count-ratio | `k_min/k_max` | Minimum aggregate line counts from Capacity, then equal service per internal line and a slower/faster line-count ratio. Equality and uniform service are additional readings. |
| count-fast | `1/k_max` | One orientation share across the busier record's minimum line count. Assumes those lines are interchangeable and exactly the minimum number is used. |
| demand | `min(1,b/π)` | Take drift as the orientation's work directly, rather than an inverse dilution. Assumes aggregate part drift equals orientation drift and minimum gain is the occupied fraction. |
| slack | `min_q(1−θ_q/(π k_q))` | Both records must have refresh slack; the scarcer unused fraction controls the orientation. Assumes the orientation consumes exactly that normalized spare capacity. |
| legacy | `r_i r_j` | Existing moment-motivated product, retained only as a baseline, not a new candidate or pillar derivation. |

No candidate is promoted to Lean. The script evaluates **every candidate on every comparison**, including Ω's conditional spectrum ledger, heavy baryon averages, and both Δ conventions. Full tables follow below.

### Inputs, conventions, and limits

`tools/spin_level_occupancy.py` evaluates `RowTemplate.row_s`, `row_c`, `row_b`, `LightPair.pair_sum`, `Impedance.geometricIndex_exact`, and the existing nucleon ledger formulas using ordinary floating-point arithmetic. It is a cheap numerical diagnostic, not a certified enclosure. The only dimensionful conversion is the canonical electron MeV unit. PDG quark masses are not inputs.

Light slots use the same isospin mean everywhere, `(upRow+downRow)/2 = 2π`. The table also substitutes up or down uniformly to show this convention does not rescue the rules. The exact current charm formula gives **2017.3455**, not the task's approximate 2021: `2021 − 1 − 3 + Toll + Margin`. This small correction does not change the failures.

The minimum aggregate line counts are l:1, s:2, c:15, b:69. They follow as *necessary capacity counts only if* the FC row is an absolute demand on this clock. FC `ReadoutScale` preserves common-scale colour ratios; it does not itself turn each row into an isolated part mass or a measured eigenphase. Absolute inverse-demand and integer-count candidates need that additional clock/scale identification. The demand-ratio candidate does not need the common multiplicative scale.

Also, `RestExecution.model` has intake π, Map gain 1, and tolerance π: persistence requires θ ≤ π. Simply increasing intake for charm or bottom leaves its Map condition violated. A multi-line realization needs its internal phase/reference state and distribution of drift, not just an integer `ceil(θ/π)`. The script tests an aggregate-capacity extension, not an already constructed persisting heavy-part execution.

The baryon factors are the existing aligned-pair differences: 3/2 flips for Δ−N, Σ*−Σ, Ξ*−Ξ, Σ_Q*−Σ_Q and Ω_c*−Ω_c; one light flip for the spin-averaged Σ_Q−Λ_Q. Σ−Λ is `3 line (f_ll−f_ls)`. The spin average removes the heavy–light term within the supplied spin account; it does not establish cancellation of every possible whole term.

Ω has no spin partner splitting in this set. Its row is explicitly the **conditional existing signed SpinFlip ledger**,

```
M_Omega = M_N(PM) + 3 strangeStep + (9/4) line (f_ll+f_ss).
```

This carries the proposed nucleon anchor, strange step and signed zero-point convention. It is not an independent measurement of `f_ss` and cannot select a rule just because its absolute mass happens to agree. In particular, slack gives Ω 1669.2 MeV but fails the direct heavy splittings badly.

The legacy column uses the PM nucleon light share and strange step; for heavy entries it provisionally identifies c/b with their FC rows. The source `flipPrice` itself leaves those ratios as arguments. These heavy legacy numbers are a diagnostic convention, not a newly derived canonical heavy share.

### What the tests establish

* `ratio` gives K*−K 22.8 MeV and D*−D 1.93 MeV. It also makes D_s*−D_s about **27.2 times** D*−D; the comparison ratio is 1.013. It gives unity for every equal-demand pair, contradicting φ−η_s and J/ψ−η_c under the direct-splitting reading.
* `fast` and `count-fast` produce the desired heavy-part-only dependence, but their magnitudes are too small: D about 42 versus 142 MeV, B about 9 versus 45 MeV. `slow` leaves a light-heavy pair completely full. Reversing the ratio also leaves everything full.
* `product` imposes strange suppression even with a heavy partner, contrary to D_s≈D and B_s≈B. Quantization to minimum line counts does not cure that dependence or the heavy magnitudes.
* `demand` reverses the trend: heavy pairs fill while the light pair is nearly empty. `slack` predicts D about 2.75 MeV and B about 5.38 MeV; its isolated good-looking Ω value is not evidence for the rule.
* Fixed independent per-part factors fail independently of numerical normalization. K fixes a strange factor about 0.64 when light is normalized to one; φ's fraction about 0.533 asks for a strange factor about 0.730, while D_s/D asks for 1.013 and B_s/B for 1.068. One fixed strange multiplier cannot have all of these values.
* With the supplied spin weights, both Σ*−Σ and Ξ*−Ξ equal `(3/2) flipPrice(l,s)`. Their 23.69 MeV discrepancy cannot be fixed by **any** universal additive function of only the two part records. One needs spectator/whole dependence or additional spin-dependent terms in the splitting.

## What is missing from PM here

The existing theorems constrain a **specified** model. They do not define the orientation sub-record's generator, its drift, its disturbance spectrum, or its service requests to the constituent lines. Map gives `drift ≤ gain × tolerance`; Capacity bounds allocation and, with a supplied repeating queue, fixes service to supplied demand. Neither says orientation demand equals a constituent's total FC demand, nor says inverse total demand is an occupation fraction. Margin's viable site and Governor's unitary norm do not add that missing equation.

There is an explicit underdetermination witness already in Lean: `CapacityPartitioning.feasible_family` gives a continuum of allocations satisfying the same work/capacity constraints, and `feasible_with_idle_capacity` permits unused capacity. For a fixed reservation of nine levels, uniform occupations `π/4` and `π/2` both satisfy `occupied_le_reserved`, with totals 9π/4 and 9π/2 per tick. These examples demonstrate that the reservation/feasibility theorems cannot determine occupation; they are not proposed fully instantiated hadron dynamics.

What would close the question is an admitted orientation update on the actual multi-line constituent state, an orientation readout and phase tolerance, a derived demand/service relation over a common refresh, and its coupling to the spectator/whole. Symmetry can then force equal occupation of indistinguishable colour levels **once their total service is known**. Economy alone cannot choose a number without a specified work constraint.

The failures point at the assumption **“a pair's orientation occupation is determined by a scalar, environment-independent function of the two total part rows.”** They do not disprove the nine-level reservation or establish a new empirical law. Even a successful numerical formula would remain a reading until its demand and update were derived.

## Pion by-product

Spin 0 removes the orientation sub-record; it does not set the remaining binding/reference/boundary occupation. The isospin-mean ρ−π comparison exceeds nine lines by 15.95 MeV; using π⁰ alone gives 19.01 MeV. An occupied fraction 1.0257 is outside the reservation bound if the splitting is attributed entirely to these nine levels. Thus at least the cancellation/readout assumption needs an additional term or transition effect. There is no derivation here placing that residual in π⁰'s slack. TODO §6 now distinguishes these statements.

## (c) Changes and checks

Committed work comprises the bounded FC forcing proof and its full-tier specialization; the `ClosedHold` finite-tier specialization; clarification of the surviving `PairSubRecord` price reading; the reproducible comparison script and this report; and HadronsSubstrate/E8Action/FC OVERVIEW and TODO updates. **Nothing in Lean replaces the spin occupation product: the orientation demand/service law is missing.** No new measured constant enters `src`.

Targeted Lean checks cover the changed forcing and closed-hold modules, the nonvacuity check, `PairSubRecord`, and downstream `NucleonLedger`. The standalone nonvacuity check is shipped with the diagnostic under `tools/check_closed_hold.lean`. Only fast individual-file checks are used; no full build or whole-tree audit is claimed. A targeted `lake build ParticleConstants.RegulationForcing` initially failed because the sandbox could not remove an external cached artifact; subsequent direct `lake env lean -o ...` checks write only the required module artifacts.

Reproduce the tables with `python3 tools/spin_level_occupancy.py`; use `--json` for machine-readable results. Run the proof diagnostic from the repository with `lake env lean tools/check_closed_hold.lean` after the two changed modules' artifacts are current.

## (d) What remains a reading

The level-to-line identification; physical colour-blind admission; `Closes` as an owned geometric sphere; the actual admitted displacement dynamics; `TierPersistence` as a physical restoration condition; a common FC-row clock for aggregate heavy demand; multi-line phase sharing; orientation service and its dependence on the whole; cancellation of non-spin terms in mass differences; the legacy product price; and the absolute Ω ledger remain distinct application readings. The bounded forcing proof and the numerical falsifications do not close them.

## Source map

The report's claims refer to the repository versions in this change:

* `src/ParticleConstants/RegulationForcing.lean`: `forced_fresh_bounded`, `forced_fresh`, `TierPersistence`.
* `src/HadronsSubstrate/ClosedHold.lean`: `admitted_covers`, `regulates_forced`, closed/open specializations.
* `src/HadronsSubstrate/NucleonInterface.lean`: `no_flux_admissible`.
* `src/E8Action/Execution/RestExecution.lean`: `model`, `map_gain_covers`.
* `src/PersistenceMechanics/Execution/CompositeExecution.lean`: interface fields, `Persists`, `own_capacity_needed`.
* `src/PersistenceMechanics/CapacityPartitioning.lean`: `capacity_of_levels`, `occupied_le_reserved`, `service_balance`, `feasible_family`.
* `src/E8Action/PairSubRecord.lean` and `PairSpin.lean`: colour counts, encoding levels and aligned-pair weights.
* `src/ParticleConstants/{RowTemplate,LightPair,ReadoutScale}.lean`: input formulas and scale boundary.
* `src/HadronsSubstrate/{SpinFlip,NucleonLedger,CompositeMasses}.lean`: existing conditional accounts.
* `tools/{pair_spin_flip,spin_scaling_tests}.py` and the task: frozen comparison inputs.

## Complete numerical tables

# FC rows and proposed demand/line interpretation

|part|row (electron units)|theta=row/43|ceil(theta/pi), min 1|
|---|---:|---:|---:|
|u|4.000000|0.093023|1|
|d|8.566371|0.199218|1|
|s|171.029405|3.977428|2|
|c|2017.345497|46.915012|15|
|b|9240.345497|214.891756|69|
|l|6.283185|0.146121|1|

line = 69.030074 MeV; PM light share = 612.472723; strange step = 175.063130 MeV.

|comparison (MeV)|observed|ratio|reverse|fast|
|---|---:|---:|---:|---:|
|rho-pi|637.22|621.27|621.27|621.27|
|K*-K|397.97|22.82|621.27|490.71|
|phi-eta_s|330.96|621.27|621.27|490.71|
|D*-D|142.00|1.93|621.27|41.60|
|Ds*-Ds|143.80|52.67|621.27|41.60|
|B*-B|45.40|0.42|621.27|9.08|
|Bs*-Bs|48.50|11.50|621.27|9.08|
|Jpsi-eta_c|113.00|621.27|621.27|41.60|
|Delta-N(BW)|293.08|310.64|310.64|310.64|
|Delta-N(pole)|271.08|310.64|310.64|310.64|
|Sigma*-Sigma|191.43|11.41|310.64|245.36|
|Xi*-Xi|215.12|11.41|310.64|245.36|
|Sigma_c*-Sigma_c|64.44|0.97|310.64|20.80|
|Sigma_b*-Sigma_b|19.43|0.21|310.64|4.54|
|Omega_c*-Omega_c|70.70|26.34|310.64|20.80|
|Sigma_c-Lambda_c(avg)|210.47|207.09|207.09|207.09|
|Sigma_b-Lambda_b(avg)|206.45|207.09|207.09|207.09|
|ud bad-good(lattice)|198.00|207.09|207.09|207.09|
|Sigma-Lambda|77.47|199.48|0.00|43.52|
|Omega mass(ledger)|1672.45|1774.74|1774.74|1742.10|

|comparison (MeV)|observed|slow|product|count-ratio|
|---|---:|---:|---:|---:|
|rho-pi|637.22|621.27|621.27|621.27|
|K*-K|397.97|621.27|490.71|310.64|
|phi-eta_s|330.96|490.71|387.59|621.27|
|D*-D|142.00|621.27|41.60|41.42|
|Ds*-Ds|143.80|490.71|32.86|82.84|
|B*-B|45.40|621.27|9.08|9.00|
|Bs*-Bs|48.50|490.71|7.17|18.01|
|Jpsi-eta_c|113.00|41.60|2.79|621.27|
|Delta-N(BW)|293.08|310.64|310.64|310.64|
|Delta-N(pole)|271.08|310.64|310.64|310.64|
|Sigma*-Sigma|191.43|310.64|245.36|155.32|
|Xi*-Xi|215.12|310.64|245.36|155.32|
|Sigma_c*-Sigma_c|64.44|310.64|20.80|20.71|
|Sigma_b*-Sigma_b|19.43|310.64|4.54|4.50|
|Omega_c*-Omega_c|70.70|245.36|16.43|41.42|
|Sigma_c-Lambda_c(avg)|210.47|207.09|207.09|207.09|
|Sigma_b-Lambda_b(avg)|206.45|207.09|207.09|207.09|
|ud bad-good(lattice)|198.00|207.09|207.09|207.09|
|Sigma-Lambda|77.47|0.00|43.52|103.55|
|Omega mass(ledger)|1672.45|1742.10|1716.32|1774.74|

|comparison (MeV)|observed|count-fast|demand|slack|
|---|---:|---:|---:|---:|
|rho-pi|637.22|621.27|28.90|592.37|
|K*-K|397.97|310.64|621.27|227.99|
|phi-eta_s|330.96|310.64|621.27|227.99|
|D*-D|142.00|41.42|621.27|2.75|
|Ds*-Ds|143.80|41.42|621.27|2.75|
|B*-B|45.40|9.00|621.27|5.38|
|Bs*-Bs|48.50|9.00|621.27|5.38|
|Jpsi-eta_c|113.00|41.42|621.27|2.75|
|Delta-N(BW)|293.08|310.64|14.45|296.19|
|Delta-N(pole)|271.08|310.64|14.45|296.19|
|Sigma*-Sigma|191.43|155.32|310.64|113.99|
|Xi*-Xi|215.12|155.32|310.64|113.99|
|Sigma_c*-Sigma_c|64.44|20.71|310.64|1.38|
|Sigma_b*-Sigma_b|19.43|4.50|310.64|2.69|
|Omega_c*-Omega_c|70.70|20.71|310.64|1.38|
|Sigma_c-Lambda_c(avg)|210.47|207.09|9.63|197.46|
|Sigma_b-Lambda_b(avg)|206.45|207.09|9.63|197.46|
|ud bad-good(lattice)|198.00|207.09|9.63|197.46|
|Sigma-Lambda|77.47|103.55|-197.46|121.46|
|Omega mass(ledger)|1672.45|1697.08|1626.65|1669.20|

|comparison (MeV)|observed|legacy|
|---|---:|---:|
|rho-pi|637.22|621.27|
|K*-K|397.97|398.42|
|phi-eta_s|330.96|255.50|
|D*-D|142.00|188.62|
|Ds*-Ds|143.80|120.96|
|B*-B|45.40|41.18|
|Bs*-Bs|48.50|26.41|
|Jpsi-eta_c|113.00|57.27|
|Delta-N(BW)|293.08|310.64|
|Delta-N(pole)|271.08|310.64|
|Sigma*-Sigma|191.43|199.21|
|Xi*-Xi|215.12|199.21|
|Sigma_c*-Sigma_c|64.44|94.31|
|Sigma_b*-Sigma_b|19.43|20.59|
|Omega_c*-Omega_c|70.70|60.48|
|Sigma_c-Lambda_c(avg)|210.47|207.09|
|Sigma_b-Lambda_b(avg)|206.45|207.09|
|ud bad-good(lattice)|198.00|207.09|
|Sigma-Lambda|77.47|74.29|
|Omega mass(ledger)|1672.45|1683.30|

## Occupation fractions inferred from direct splits (comparison reading)

|comparison|observed/(reserved lines * line)|
|---|---:|
|rho-pi|1.0257|
|K*-K|0.6406|
|phi-eta_s|0.5327|
|D*-D|0.2286|
|Ds*-Ds|0.2315|
|B*-B|0.0731|
|Bs*-Bs|0.0781|
|Jpsi-eta_c|0.1819|
|Delta-N(BW)|0.9435|
|Delta-N(pole)|0.8727|
|Sigma*-Sigma|0.6163|
|Xi*-Xi|0.6925|
|Sigma_c*-Sigma_c|0.2074|
|Sigma_b*-Sigma_b|0.0625|
|Omega_c*-Omega_c|0.2276|
|Sigma_c-Lambda_c(avg)|1.0163|
|Sigma_b-Lambda_b(avg)|0.9969|
|ud bad-good(lattice)|0.9561|

## Light-row sensitivity (same substitution in every light slot)

|light row|ratio K|ratio D|ratio Ds|fast D|count-fast D|
|---|---:|---:|---:|---:|---:|
|u|0.02339|0.00198|0.08478|0.06696|0.06667|
|d|0.05009|0.00425|0.08478|0.06696|0.06667|

No objective was minimized, no exponent searched, and no candidate was adjusted after comparison.
