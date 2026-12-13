# PM-first structural review of HadronsSubstrate and HadronConstants

Reviewed baseline: `7beec81fd3e2b6d255304716c17025ac0121daa3`, branch `main`, 2026-12-12.
The review follows AGENTS.md, SCOPE.md, tools/ai_lint.txt and both libraries' README/OVERVIEW/TODO.

The main problem is a missing common execution and ownership map. The tree proves useful geometry, finite-register facts, proposed ledger identities and conditional interface fits, but repeatedly treats them as a constructed hadron's occupied six-pillar dynamics. That inference is unsupported. Two concrete double bookings can be corrected without changing any mass definition. No new occupation law, strange coefficient or whole-spin generator is selected. The old allocation theorems were not kernel contradictions: the errors were their advertised mass-accounting interpretation without a conservation contract. The repaired contracts remain conditional physical accounts.

## (a) Ranked structural findings

| Rank / severity | Assumption and use | Evidence and PM argument | Correction or missing construction |
|---|---|---|---|
| 1 — high, fixed accounting error | A total occupied phase can also be additional interface overhead. `NucleonInterface.nucleon`; `MesonLines.pion0Beta` and `pion0Overhead`. | CompositeExecution defines overhead as work paid in addition to part demands. Expanding its slack gives `overhead + sum demand <= capacity + sum intake`. The old nucleon books the full cone above every positive part demand. Pi0 gives the parts the entire mass and then adds upkeep again. | Book residual cone demand at the interface; remove separately booked upkeep from pi0's constituent budgets. Prove both phase-partition identities. Preserve mass definitions. |
| 2 — high, central missing instance | The whole merely “carries persistence” with no mass/work contribution, and `HandoffUpdate.closed` supplies the proton's whole. README, OVERVIEW and NucleonLedger commentary. | The constructor takes arbitrary admitted `w`; persistence is an explicit premise. HandoffUpdate constructs a `Split` and proves a norm identity, not a `PillarNecessity.Model`. No theorem equates whole demand with zero or identifies its spin/readout with the mass ledger. The supplied whole's tick/readout is not derived from the part tuple/binding and its physical clock is not identified. | Correct claims. Construct the whole's state, joint update, common clock, readout, demand, Map drift/tolerance, viable neighbourhood, duration floor and feedback law; establish primitive ownership/shared funding. No model is fabricated in this review. |
| 3 — high, unsupported decomposition | Baryon spin is an additive collection of independently held pair records, so separate pair encoding bounds can be added. PairSubRecord, NucleonLedger/MesonLines descriptions and SpinFlip's universal pair price. | `held_on_all_colours` is conditional on a supplied readout and candidate set; it proves no pair persistence or register independence. Three pair colour marginals have 3 candidates each, but a simple joint three-colour assignment has 6 candidates, not their independent product 27. Exact overlapping triplet projectors do not commute; their sharp sum 3/2 is not a classical number of separately aligned records. | Remove the independent-record implication and duplicate alignment definition. Supply the joint colour/spin state, update, metadata and service requests. A whole-held spin is compatible with the same StateIdentity theorem, but is not forced by it. |
| 4 — high, scope error / missing heavy instances | “Line-tier constituent” means one principal-phase line, and three semantic parts imply intake at most 3pi. NucleonInterface uses LightParams.record; HadronForm labels strange constituents line parts. | A support dimension and a phase budget are different quantities. Conditional row/phase counts are u 0.0296, d 0.0634, s 1.2661, c 14.9335, b 68.4022 lines. CompositeExecution already permits arbitrary admitted records; only its one-line lemmas assume intake <= pi. No concrete strange/heavy constituent has actually been supplied to the nucleon constructor. | Add general per-part budget bounds and retain one-line lemmas as specializations of one proof. Do not claim an existing false heavy-instance hypothesis was found. Actual multi-line FC records, a common clock/scale and their Map realization remain missing. |
| 5 — high, false sufficiency claim | Six named scalar terms, finite event weights or uniform cycle credits establish the hadron's six pillars. MesonMasses, Units.cell_is_minimal_defect, TollGovernor and former OVERVIEW audit. | A decomposition of geometricIndex is algebra. Toll in PillarNecessity needs a positive duration floor; Governor needs the specified feedback recurrence/bound. Neither follows from an event fraction or a uniform supplied credit. Cardinality does not construct an occupied execution. | Correct source documentation and replace the six-pillar-presence table with an audit of actual hypotheses. Preserve the scalar results. Derive the missing models and physical event admission before assigning these terms to a whole. |
| 6 — medium/high, unsupported pricing/reading | Two valid cover returns force sigma/2 occupied cells, and colour isolation forces a probe to read M/3. HadronForm.lineCost, Units.strangeStep, MagneticShare. | Return cardinality fixes no rate, service total or quotient price. The full register count is sigma; a half-step is an additional allocation. `symmetric_share` assumes both a total and full permutation symmetry; no-isolated-mass does not establish either or fix effective probe inertia. | Keep existing coefficients/values as proposals. Remove the purported derivations. Reuse the canonical strangeStep in MagneticShare. Derive the service quotient and probe operator/response. |
| 7 — medium, fixed logical overstatement | A minimum occupancy number can be derived only if the minimizing placement is unique. Occupancy docstrings. | Two singleton placements can both minimize cardinality at the known value 1. `tied_minimal_of_moved` proves distinct equal-cardinality placements, not indeterminacy of their minimum number. | Correct the statement; preserve the valid theorem. The supplied persistence predicate and physical placement map remain open. |
| 8 — medium, remaining dynamical gap | A lighter conserved final proves a whole's Margin failure and selects its first physical decay. ChannelClass/SpinFlavorMasses descriptions. | Kinematics and label predicates do not supply a transition, nonzero coupling, viable set or disturbance. A specified whole update is required to identify a failed pillar. | Correct ChannelClass's source claim. Keep label/threshold theorems. Derive physical channel admission and whole dynamics before claiming a Margin failure. |

The pair-price obstruction remains exact **within its stated account**: the existing spin weights give both Sigma*−Sigma and Xi*−Xi as `(3/2) flipPrice(l,s)`. The frozen tests distinguish them. This rejects a universal fixed additive scalar pair price together with complete attribution of those splittings to that account. It does **not** prove that every Hamiltonian written as pair operators fails, or that an irreducible three-body force is necessary: spectator-dependent states/service or an extra whole contribution can change the effective matrix elements.

## Structural tests run before Lean edits

The reproducible test is `python3 tools/hadron_structure_review.py --json`. It uses the earlier canonical comparison diagnostic's PM formulas for rows and units. It introduces no PDG quark masses, fitted coefficient, searched exponent or new mass correction. The tests are conservation identities and counterexamples to implications, not candidate spectrum fits.

| Check | Before / implication tested | Corrected result or counterexample |
|---|---|---|
| Nucleon total phase | Cone is 1849 events; illustrative u,u,d row demands add 16.56637 events above it in the old interface. | Parts plus residual interface demand total 1849 events. These example rows are not asserted to be the selected constituent modes. |
| Pi0 total phase | Proposed mass 264.143427 events; old constituent-plus-interface demand 268.038457. Upkeep is double counted by 3.895030 events. | Budgets plus upkeep total 264.143427. Per-line beta changes from 3.071435 to 3.026144 rad/tick. |
| Nucleon own-capacity budget | Old sufficient premise was `cap >= Delta`. | Correct total-phase accounting needs `cap + 3pi >= Delta`, or cap >= 33.575222 per tick. The necessary lower bound above 10pi and rounded deficit of 11 lines remain. This does not select the actual capacity or occupation. |
| Multi-line slack | Three semantic parts do not universally imply slack <= 3pi. | Intake budgets pi, 2pi, 17pi and the illustrative u,s,c demands give slack 11.846390 > 3pi = 9.424778. Budgets need not be saturated/minimal; no such premise exists in the generic structure. |
| Joint colour candidates | Marginal counts 3,3,3 do not imply independent product candidates. | Six assignments of three distinct colours realize all three marginals; product count would be 27. This is a finite-state witness, not a claim about the full physical colour Hilbert space. |
| Joint spin | Three overlapping triplet projectors can be read as independent classical alignment bits. | For `P_ij=(I+Swap_ij)/2`, an entry of `[P_12,P_23]` has magnitude 1/4. On a singlet(12) times spin-up(3), their sum has exact eigenvalue 3/2. All matrix arithmetic uses rational fractions. |
| Probe share | A total determines equal thirds. | Both (2,2,2) and (1,2,3) total 6; full permutation symmetry singles out the former only when supplied. |
| Minimum cardinality | A tied minimum placement makes its minimum number unknown. | Distinct singleton placements share minimum cardinality 1. |
| Half-step template | Register sigma and two returns fix occupied half-price. | No demand/rate equation is present. The existing kaon identity merely sums chi+sigma/2+sigma/2 = chi+sigma. |

For the heavy-part patterns, the earlier nine-rule diagnostic still supplies the evidence: minimum-line/inverse-demand dilution can yield heavy-only dependence but fails the magnitudes. This review therefore changes capacity interfaces, not the spin law. Multi-line structure alone resolves neither the strange-partner factors nor D_s≈D and B_s≈B.

## What a multi-line part can mean here

A constituent can be an admitted execution whose aggregate intake spans several lines, or a lower composite with an admitted whole. The generic interface already accepts the former, but no conversion from an arbitrary lower CompositeExecution to such an aggregate is automatic. Summing intakes is not enough: the aggregate needs a state/readout, update, trace identity and all six pillars. Its internal references and phase sharing must satisfy Map, not merely Capacity.

The new substrate-free results are:

```
slack_le_budgets:
  intake_i <= budget_i, demand_i >= 0  =>  slack <= sum budget_i
own_capacity_needed_budgets:
  overhead - sum budget_i <= own capacity
  (with persistence and the same intake/demand bounds)
total_demand_le_capacity:
  overhead + sum demand_i <= own capacity + sum intake_i
  (with persistence)
```

For k_i admitted lines use `budget_i = k_i pi`. The existing one-line lemmas specialize the same proofs; no second composite type or competing line/mass definition is added. FC row/Delta as an absolute demand still needs its common-scale/clock identification. A heavy aggregate cannot be made a persisting one-line RestExecution merely by increasing intake: its Map drift/tolerance also needs an internal realization.

## Pillar placement by ledger row

These are candidate work owners and roles, with the limits stated explicitly. An interface rule constrains several records; it is not itself an additional persisting subsystem with six pillars merely because it has a name.

| Ledger row | System / constraint / pillar role | What the current theorem actually establishes |
|---|---|---|
| Nucleon hold Delta^2 | collective occupied region; Capacity shared across parts and additional interface work | cone cardinality; after the repair, a conditional total-phase allocation. It is not extra cone work above all parts. |
| Reference -1/D | shared colour reference; reversible readout plus Capacity allocation | unit reference cost and symmetric 1/D shares under explicit total/symmetry. Negative-credit funding and the row identity are readings. |
| Covering -pi D | binding Protocol saving on an owned boundary | scalar covering identity and split-pricing bookkeeping for supplied dynamical work. Actual execution, paid baseline and removed work are not fixed. |
| Boundary | proposed content/electric response; possible Impedance constraint at the interface | the ledger formula; zero-incident transfer admissibility does not derive its content/electric coefficients or their work ownership. |
| Binding | proposed residual Toll/Margin charges | the named signed cell terms and their smallness. These are not the entire binding occupation, a duration floor or a feedback law. |
| HadronForm hold/template | conditional geometry plus proposed occupation account | catalogue switches and scalar template identities. Closes-to-owned-sphere and occupied services remain admissions. |
| HadronForm lineCost | proposed constituent/interface extra work | sigma*lineParts/2 times the cell budget is defined. Return-count two does not force its coefficient. |
| Kaon additional strangeStep | proposed account outside template and Rest | `kaon*_template` is `template + strangeStep + rest`, not simply template+rest. Its additional term is not a proved spin credit. |
| HadronRest unit/tollLegs/marginShare/chargeLoad/other | residual coefficient slots; physical owners not yet selected | algebraic residual values. Names do not decide part/interface/whole ownership or prove the corresponding pillar dynamics. |
| Meson cell line/upkeep | maximal line allowance and remaining substrate budget terms | cellBudget_split and bounds. Capacity reservation does not select saturation or an actual mass allocation. |
| MesonLines allocations | part line demands plus additional interface demand | conditional fits and the corrected pi0 budget partition; equality to actual charged-meson occupation requires additional mode equalities. |
| Whole | collective record; Map may include spin orientation, Governor may constrain its feedback | an arbitrary supplied w and a theorem that it has six pillars if it persists. Its state, spin demand and relation to ledger rows remain unspecified. |
| TollGovernor | finite emission event / symmetric cycle credit | counts and scalar equalities, not the whole's Toll floor, Governor recurrence or lifetime. |

There is no PM argument forcing all residuals onto the whole or forcing all spin work onto pairs. Their event identity, causal owner, disturbance/readout and common clock must select the placement. Merely relabelling a scalar is not a repair.

## (b) Lean and documentation changes

1. Added the general intake-budget and total-demand interface theorems in PersistenceMechanics.Execution.CompositeExecution. Existing one-line results now specialize the canonical budget proofs.
2. Corrected NucleonInterface.nucleon to book `max 0 (Delta − sum partDemand)` as additional interface work. The maximum is inactive under its one-line part bounds. Added `nucleon_phase_partition`; restated `nucleon_binding_capacity` using total demand; weakened the sufficient capacity premise to `Delta <= cap + 3pi`. This preserves the constructor's parameters, labels and whole input.
3. Corrected MesonLines.pion0Beta to exclude its separately booked upkeep and added `pion0_phase_partition`. The conditional binding theorem still holds. Charged-meson descriptions no longer claim that upper bounds force saturated physical lines.
4. Deleted the duplicate PairSubRecord.alignedPairs and its two helper values. NucleonLedger.spinOccupation now takes `twoS : Nat` and uses the canonical PairSpin.alignedPairs. Its nucleon/Delta values and Delta increment are unchanged. This is an intentional internal API change, not a compatibility alias.
5. MagneticShare.strangeShare reads Units.strangeStep rather than duplicating its formula. The expression's value and moment bounds are unchanged.
6. Corrected source claims in PairSpin, PairSubRecord, Units, StrangeCarrier, TollGovernor, NucleonBase, NucleonLedger, HadronForm, HadronRest, MesonMasses, MagneticShare, ChannelClass and Occupancy. They now distinguish conditional algebra from physical record/ownership/persistence claims.
7. Rewrote both libraries' README/OVERVIEW and TODO maps. Updated the affected upstream E8Action/PersistenceMechanics overview and open application obligations. Added the reproducible structural diagnostic and a targeted Lean check for conservation, multi-line budget specialization, retired-name absence and allowed axioms.

No CompositeMasses definition changes. No change to the strange-step coefficient, exported nucleon/meson masses, magnetic moments or Delta increment. The changed numerical quantities are the internal pi0 constituent budget and the conditional nucleon interface allocation/capacity premise. No formula was chosen to improve a data comparison.

## (c) TODO rewrites: open items only

HadronsSubstrate now orders the remaining work as:

1. One occupation account and a concrete whole execution, including charged-meson mass equalities.
2. A joint spin record, metadata and service, avoiding unproved pair-register additivity.
3. Admitted FC constituent records and common-scale/clock identification across tiers.
4. Physical closure, reference funding and binding execution.
5. Derivation of residual ledgers, the strange half-step and Lambda-specific rest.
6. Probe response, physical channel admission, mixing, dressing and spectral current weights.

HadronConstants now orders its remaining work as:

1. Physical occupation, currency and the relation of full register work to the proposed half-step.
2. Reference and residual work, including credit signs and distinct Toll/Margin currencies.
3. Actual Toll duration and Governor feedback dynamics.
4. Current/state identifications and the external/model inputs in strong dressing.

Completed algebra and failed numerical searches are kept in the overview/report and comparison tools rather than presented as open TODO tasks. The lists retain still-open Lambda, boundary/content/electric, neutral-meson, cloud and downstream spectral obligations without the old stale section references or fit-driven leads.

## (d) What still looks off, and what would resolve it

**The leading geometry does not determine the occupied dynamics.** A causal cone has Delta^2 events, but that count alone establishes no demand per event, mode occupancy or whole-record viability. Likewise a colour-neutral carrier-count lower bound plus a placement assumption does not derive a physical pion state. The fix needs an admitted joint update and occupation/readout map, not a new decomposition of the same integers.

**The whole's work may already be partly represented in a ledger, but its ownership is unspecified.** The absence of an explicitly named whole mass row does not prove zero whole demand. Adding a fresh row now could double count again. Derive the primitive work and sharing/funding before adding or moving a mass term.

**The half strange step still has no PM occupation argument.** Finite direction labels and two returns have different types from paid per-cycle service. The current full-cell coefficient and half-step split preserve old values, but do not select the physical allocation. Comparing phi cannot supply that missing premise.

**Reference and probe symmetry need an actual physical reading.** Equal shares follow from a supplied permutation symmetry of the allocation, not from the inability to read a lone colour mass. Parts with different FC records are not automatically interchangeable for a probe or spin service.

**Decay naming outruns the dynamics.** Mass gaps and allowed final labels are useful constraints. They establish neither a nonzero transition amplitude nor failure of a specified viable set. A complete whole execution and channel admission are still required.

**The generic capacity sign is also unguarded.** Interface.capacity is a real field without a nonnegativity premise. An aggregate account with intake 1, demand 1/2, overhead 0 and own capacity -1/4 passes its budget inequality. This is not an actual negative-capacity nucleon instance: the repaired nucleon contract derives a strictly positive capacity lower bound. A framework-wide nonnegative-resource contract needs an audit of all composite constructors and whether any signed subsidy is intentional; it is not silently added to the existing global type here.

**StrongDressing remains a hybrid conditional input layer.** Its perturbative QCD/FOPT coefficients are externally supplied theoretical numbers; the fifth coefficient, remainder allowance and running/electroweak intervals are model/tool inputs. The polynomial interval theorem does not certify a physical RGE solution or derive those coefficients from PM. These are not new measured masses and were not removed or fitted; their provenance is now explicit in the library map.

Neither one-line correction nor whole-held compatibility resolves the strange-partner pattern, magnetic inertia, neutral meson mixing, or the pi0/vector residual. Those remain tests of the eventual admitted dynamics, not reasons to select another scalar price.

## Coverage and validation limits

The diagnostic finds all **28** Lean modules in the two library directories reachable from their two library roots; no orphan reviewed module is outside that static closure. The project import closure contains 551 modules across PersistenceMechanics, E8Substrate, E8Action, E8Constants, ParticleSubstrate, ParticleAction, ParticleConstants, PMFlavor, HadronConstants and HadronsSubstrate. This is an import-coverage statement, not a claim of semantic review or rechecking of all 551 modules.

The review traces the ledger/record interfaces and the upstream definitions used in the findings. It does not independently certify all finite spin-flavour computations, the external perturbative derivations, or the complete transitive tree. No full build, full AuditStrict or full AuditDependencies run is claimed. Targeted Lean checks and the structural arithmetic checks are recorded separately with their actual results.

Reproduction:

```
python3 tools/hadron_structure_review.py --json
lake env lean tools/check_hadron_structure.lean
```

The Lean diagnostic needs current artifacts for the changed interface, pair-count, meson-allocation and ledger modules. It prints the axioms of the new/reworked proofs and checks that the retired duplicate is absent from their import closure.

### Checks actually completed

All functional edits passed individual `lake env lean` checks. Only the required changed module artifacts were refreshed with `lake env lean -o ...` for dependent checks. Passed modules: PersistenceMechanics.Execution.CompositeExecution, E8Action.PairSubRecord, HadronsSubstrate.NucleonInterface, HadronsSubstrate.MesonLines, HadronsSubstrate.NucleonLedger and HadronsSubstrate.MagneticShare. Targeted downstream source checks also passed for HadronsSubstrate.SpinFlip, HadronsTransitions.NeutronTransition and HadronsTransitions.PionTransition.

`lake env lean tools/check_hadron_structure.lean` passed. It verifies multi-line budget specialization, pi0 conservation, unchanged proposed spin values and absence of the retired duplicate. The seven printed proof dependencies contain only `propext`, `Classical.choice` and `Quot.sound`.

The Python structural tests, exact rational commutator check, source reachability check, source syntax parse and `git diff --check` passed. `git diff --exit-code 7beec81 -- src/HadronsSubstrate/CompositeMasses.lean` confirms that the canonical mass-definition file is unchanged. No full build or whole-tree audit was run.
