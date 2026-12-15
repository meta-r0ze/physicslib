# Does persistence select the first transfer?

## Result

The current PM admissions **do not force a schedule or s12**. They do
give a selection test independent of the primitive program. Compare
two executions at the same local task and charge the *net recurring
difference*, including the cost of keeping the task viable. A redundant
path record loses if a clean realization does the same work more cheaply.
The missing fact is whether the return task and the local load actually
satisfy that comparison. This is a question about the service that has
to persist, even with no clock assignment.

## Schedule selection

The three witnesses in FirstPort.export_order share every visit except
recordExport and its time. In WireSchedule.visitFlag that event has no
certified flag. Even a marked export changes the certified subtotal
by exactly zero. The cost difference is the difference of the
remainders. Zero subtotal difference does **not** make export free.
SectorToll.duration_floor gives a duration for a registered transition.
TickRegistration counts typed landings. Neither proves that the
difference of complete accounts is positive.

Write B for common work, E and L for the two export remainders, R for
the nonexport remainder. Within this triple the no-export schedule
wins strictly iff R < min(E,L). Equality at the lower value gives a
tie. If export is the only difference and costs a positive recurring
toll, no export wins for every positive price. For the full family the
useful condition is local replacement: each execution retaining a
distinguishing record has an admitted clean alternative of lower total
recurring cost. It need not be the same alternative for every schedule.
This excludes all such histories from minima. Comparing one triple
cannot establish a global optimum.

The Python controls charge each export one unit and let the alternative
return cost zero, one or two. All three outcomes occur with a positive
export charge. These are countermodels to a sign inference, not
estimates of physical costs. RestorationResponse.roundtrip_response
and roundtrip_instruction_price already distinguish net and primitive
billing. Returning a record can cost work. ReferenceMaintenance can
also restore a live field by retaining its discrepancy. Deleting
the record without providing an alternative may violate admission.

WireSchedule.best_survival_iff compares survival at positive inverse
price with a common baseline. Selection.selection additionally needs
a long-run rate gap for concentration with general positive priors.
An isolated finite saving need not select an asymptotic winner. Neither
the prior nor the rate is chosen here.

## What has to persist?

FirstPort.recombine gives a common final packet. Its intermediate
down bit can distinguish histories, and after_consumer can clear it.
Exporting the same bit on both paths causes no distinction. Conversely
an absent export can leave a distinguishing guard in an ignored bank.
The coherence criterion concerns *all* residual records, not a Boolean
export annotation.

Reversible Encoding protects the admitted distinction. A joint
isometry can copy a basis label while preserving the entire encoded
state. A local observer losing the copy cannot recover an arbitrary
relative phase when the records are orthogonal. A classical packet
requirement alone does not protect that phase. CompletionSelection
prices changes on the complement of a fixed isometric readout. Two
different reduced channels on that readout are not two such completions.
Capacity excludes the shared protected destination in FirstPort. With
independent classical history demands, n retained binary distinctions
need at least 2^n states by ReversibleEncoding.remainder_capacity.
This excludes indefinite fresh storage in a bounded bank. It does not
exclude an open export, correlated records or reversible reuse.

A local test that could distinguish the alternatives is a split with
change probability p followed by the inverse split. After aligning the
known path phases let u,v be normalized final residual vectors in that
comparison frame. The unwanted output is sqrt(p(1−p)) (v−u), so

    failure = 4 p(1−p) CommonResponse.linkFlag 1 u v.

The test recomputes this by matrix multiplication. Orthogonal records
at p=1/2 lose half the returns. Equal records give zero loss at every
p. A deterministic phase offset can be corrected coherently, so the
fixed-frame zero criterion is stronger than nonzero visibility.
If exact return of this local phase comparison is required for a
nontrivial split, it forces equal aligned records. Alternatively,
if the failed return is booked at positive Toll the clean alternative
wins when the saved failure price exceeds its extra running cost.
The inverse comparison is a diagnostic, not an assumed physical visit.
A passive whole never measures or repairs a record.

## Testing the amplitude

HalfTurnMixing counts six admissible vector and eight spinor carriers.
The axis stabilizer has two orbits. Closure under all permutations of
these channels is stronger than that lattice symmetry. Under Closure
and a total aperture π, HalfTurnAperture already proves equal shares.
LawSelection and PersistenceMaximin independently give uniform
normalized return weights if all labels must survive a complete tour
or the least-favoured label is optimized and uniform is admitted.
Normalization discards scale. For any nonzero common amplitude t the
conditional frequencies t²/(14 t²) are identical.

There is a conditional Economy derivation that does not postulate
permutation-invariant shares. Let a_i be channel amplitude magnitudes
on separate equally booked visits. Let D be the minimum required sum
of magnitudes and m = D/14. For every admissible load with sum ≥ D,

    Σ a_i² − 14 m² = Σ (a_i−m)² + 2m (Σ a_i−D).

If D is positive, both terms are nonnegative and equality forces
every a_i=m. A common positive Toll on the actual changed probabilities
a_i² therefore selects equal service and saturation, for any price.
A nonnegative additional loss that vanishes at the uniform clean
witness selects its zero set at the same time. The clean solution
must fit the local resources and be admitted. The lower bound on
other work must be checked, not assigned by the whole.

**Named physical premise for s12 — the quark port serves a half-turn
of amplitude.** On the proposed interface, the unit-thickness half-turn
is a compulsory sum of the 14 *amplitude magnitudes*. The actual
observed quark coefficient is a serviced channel's magnitude.
Under this identification, equal positive marginal event prices,
admission of the saturated uniform return, and no compensating saving
elsewhere, the optimum is π/14. Its clean return follows only when a
positive residual loss is part of the comparison or exact return is
required. These feasibility and pricing conditions are separate open
obligations. There is no unconditional derivation or single established
physical axiom that supplies them all.

Countertests: a free total selects zero under a pure change toll.
Charging both stay and change equally gives a constant per visit.
Different marginal prices on the 6 and 8 orbits select different
shares. Fixing probability service instead of amplitude service
changes the square root. Sharing rotation angle gives sin(π/14).
Fourteen disjoint outputs of magnitude π/14 have total probability
π²/14, so these cannot form a complete normalized column on their
own. The 14 alternatives and the three generation outcomes must
not be interchanged. No measured value enters these tests.

## Formal result and stopping point

The setup report e347bfb8 preceded the controls a02e0ff4 and Lean
proofs 0c60c7a8 in ParticleAction.Flavor.FirstSelection.

* **Schedule theorem.** export_tie covers any two schedules agreeing
  in polarity and paid flags except for recordExport. free_remainder
  proves a stronger non-identification result. For any admitted winner
  and any specified remainder floor, there is a remainder above that
  floor making just that schedule cheapest in the whole family. This
  is an adversarial freedom test of the API, never a physical price
  assignment. clean_iff proves the strict replacement test is also
  necessary for all minima to be clean in the finite family. If any
  dirty schedule exists and every minimum is clean, a minimizing clean
  witness is strictly cheaper than that schedule.
* **Coherence threshold.** return_loss and flag_properties give the
  exact local test. Let Δ be the extra cost of a clean alternative
  relative to a dirty one before pricing failure. At fixed p a clean
  comparison wins strictly iff Δ < 4 λ p(1−p) flag for positive failure
  price λ and no other differences. An orthogonal record gives flag
  1/2, hence a threshold 2 λ p(1−p). A reversible visit by itself
  does not set either Δ or λ. This comparison concerns a specified
  local inverse test. The two same-endpoint words need not realize it.
* **Joint optimum.** selected_return works for any admitted family,
  including correlated schedule and amplitude choices. The physical
  bill must bound the sum of a common baseline, a positive common
  price times the 14 squared amplitudes and the nonnegative return
  charge on a tested channel. The theorem requires a feasible witness
  within baseline plus the uniform change budget. It does not assume
  that witness has equal shares or a clean residual. Those properties
  follow for every winner, with no price calibration. Apply the bound
  for each channel whose residual is to be tested. The total floor
  prevents the trivial all-idle solution. The tested example with
  distinct orbit prices shows why label symmetry within each orbit
  alone is insufficient.

**s12 remains a named reading.** For D=π the conditional result is
s12=π/14 ≈ 0.22439948. A rotation by the same share gives about
0.22252093 and a probability share gives amplitude about 0.47370822.
The normalized channel law alone cannot choose these units. A positive
Toll is compatible with zero action difference if the same compulsory
work is paid either way. No unique physical schedule, CP phase or new
certified value is asserted. Selection has not picked an incoherent
branch. No measured input or comparison is needed.

### Scope for the other two paths

The general replacement criterion applies to both. The 14-channel
service constraint does not automatically transfer.

| Route | Established algebra | Additional physical obligation |
|---|---|---|
| Promotion, abs Vcb | PromotionPath.vcb_eq gives (π+χ)/(Z−Dπ), with D here the spacetime dimension | Show a compulsory unit-width envelope and a single serviced leg with the reference owning the covering saving. Exhibit a clean feasible return and price the saved work once. |
| Jump, s13 | VubSeriesPath.path_admittance gives 1/(2Z+π) | Establish two sequential legs with the same through-flow, a unit-width boundary, no competing bypass and a common quark amplitude readout. Show that the intermediate node retains no distinguishing copy at the selected return. |

**Recommended next step.** Test the service floor directly. Remove
one quark channel's change amplitude while retaining its sign refresh
and offer that aperture to the other channels. Identify a specific
local requirement that fails, and check whether the deficit is linear
in amplitude, probability or rotation angle. A loss of label coverage
alone supplies no numerical floor. This test precedes further clock
or implementation work.

Checks: targeted Lean typecheck of ParticleAction.Flavor.FirstSelection,
first_selection_test.py, first_port_test.py and the library level audit.
No full build was run. The ParticleAction TODO now tracks the service
and replacement criterion. ParticleFlavor tracks the units, orbit
prices and observable readout. No ParticleConstants change was needed.
