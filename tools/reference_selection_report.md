# Reference selection and chronological order

Baseline physicslib main `4d6a866c`; the current tree calls the former PMFlavor library
ParticleFlavor. Read AGENTS, SCOPE, ParticleAction maps/Node, ParticleFlavor maps, the prior
one_class_report, E8Action.PersistenceSelections, ClockSymmetry, NodeLaws, MaximinRefresh and CKM.
No source files were moved and no CKM values, factors or product order were changed.

## Result

The mathematical Margin/Economy comparison closes **with explicitly named physical admissions**.
The unconditional physical law and chronological class sequence do not yet follow from the
current execution API. The new theorem identifies the missing admissions more narrowly; it does
not substitute a fitted price, an assumed handoff, or a false Map claim for them.

### Proved support-price theorem

New module: ParticleAction.NodeReferenceSelection, exported by the Action root.
An exchange edge is indexed by its opposite class e. routingPrice w s sums w(e) for every
edge touching reference support s. This is the explicit independent-edge work model, not an
inferred complete primitive bill. singleton_price is sum(w)-w(r); large_support_price is
sum(w) for every support of size at least two. Therefore singleton_strictly_cheaper holds
for **any positive weights**, even unequal weights. selected_support_singleton reuses the
canonical FloorSelection.Selected predicate and proves singleton support provided:

1. admitted references have nonempty content;
2. at least one singleton competing program is admitted;
3. the selected price is exactly this routed-work account, with positive edge weights.

All three are visible application admissions. Completeness/ownership of actual primitive
work, shared baselines and controller/handoff costs are not silently included. This closes
the strict comparison, not physical admission of the competing programs. Different unequal
weights can select different singleton classes; uniform weights tie all three. No label is
selected by fitting or by changing the price. The generic price-independent optimization
analogy is MinimumMargin.price_independent; there is no PersistenceMechanics/Economy.lean in
the current tree. Its correction-gain model is different and is not duplicated here.

ClockSymmetry.full_generation_image is {identity, spinorSwap}, with the clock class fixed.
It does not supply S3 or force all three exchange prices equal. Under an admitted invariant
edge-price reading it can relate the two edges interchanged by that swap; the remaining edge
is a different orbit. Furthermore swap_changes_clockReading shows why a larger intrinsic
symmetry must not automatically be treated as a symmetry of the full 43-state reading.
The weighted theorem avoids needing any such equal-price inference.

### Zero content and phase

The hint that zero support fails Map is not available for this stationary model.
StationaryNecessity has **Capacity and Toll only**, and its Model has no amplitude or Map
field. VacuumCell.model(1,0) persists without testing the physical background's content.
robust_fixed_iff is also vacuous at u=0. Thus nonempty/nonzero reference content must be
admitted by the actual reference readout, or derived from normalization (nsq u=1), rather
than claimed as a theorem of stationary persistence. E8Action's nonzero reference support
and mode-record theorems already expose their nonzero hypotheses. Empty support costs zero
in this price model, so dropping that admission changes the optimum.

singleton_amplitude proves u=(u r)e_r for singleton content. fixed_singleton_one_class shows
that if u is nonzero, unitary U fixing u **exactly** fixes e_r exactly too. Scalar normalization
and phase choice are unnecessary for the operator law; for a normalized representative the
scalar has unit modulus. The literal amplitude equality u=e_r still chooses a representative.
A ray-fixed reference Uu=lambda*u with lambda!=1 is different: changing u's global phase does
not remove its eigenvalue. Its block is lambda direct-sum U(2), not 1 direct-sum U(2).
VacuumCell's physical zero-mode reading is fixed exactly by ModeRecord.stationary_fixed;
an arbitrary transfer being ray-preserving does not prove that same zero-mode contract.

## Chronological order: what fails to close

serviceTime/service_successor order actual opportunities, not assignments of reference
preparation, node passage and restoration to those opportunities. Distinct factors fix
different basis references. For one physical reference to change actively, a preparation/
transport step must lie between the passages; if instead local nodes share or relabel a
binding reference, the physical relation and resource ownership must be established.
Both interpretations remain consistent with the current fields. A passive coordinate rename
is not a demonstrated physical handoff, and a node-preserving repair word is not automatically
a reference-changing handoff. The existing native root restoration tasks explicitly preserve
the reference; their call counts cannot be reused as this missing task's cost.

No admitted handoff word specifies its paid primitives, owner, slot quota, phase price, or
deadline. Those are the missing premises. Reference work booked inside an existing service
must not be charged as another service; new work must fit real active/idle slots under an
explicit allocation. A scalar minimum support price cannot select event times.

The two Maximin stream-naming families (sector/direction gap pairs (3,4) and (4,3)) still tie.
Neither the new support comparison nor the actual service chronology ties a physical handoff
to a sector/bank/wall or assigns its deadline. It therefore does not break this tie.

### Three forward-compatible orders, not two

forwardReferenceOrders and forward_reference_order_count prove exactly three permutations
satisfy reference 2 before reference 0 (the existing forward transfer-class constraint
class 0 before class 2):

| Transfer chronology | Reference chronology | Tool-only J comparison |
| --- | --- | --- |
| 0,1,2 | 2,1,0 | about 2.999e-5 |
| 0,2,1 | 2,0,1 | about 2.997e-5 |
| 1,0,2 | 1,2,0 | about 2.923e-5 |

The existing tools/ckm_order_check.py enumerates all six orders, not two, and its own header
states that three survive this forward constraint. Its data comparisons were run only as
cheap tests; none are an admission or selection criterion. The J spread is about 2.5%.
The written CKM product remains the first order; this is not a derivation of its chronology.

All three orders contain two reference changes. An equal per-change handoff cost leaves all
three tied. Even symmetric positive prices respecting a 1<->2 swap are insufficient to infer
a unique number of minimizers: let h01=h02=a, h12=b. The three costs are a+b, 2a, a+b.
Cases a=b, a<b and a>b give respectively three, one and two minimizing orders. These are
cheap structural countermodels, not proposed physical bills. Actual handoff work/deadlines
would have to supply the further restriction; no such restriction is selected here.

## Flavor split (audit only)

See tools/flavor_split_report.md, generated by tools/flavor_split_audit.py: every one of the
83 ParticleFlavor leaf Lean modules plus the root facade is classified, with a reason, all
project outgoing/incoming import edges, isolated safety and dependency-closed move waves.
There are 78 primary Action modules and 6 primary Transitions modules. Mixed files are flagged
rather than moved wholesale without explanation. Fourteen isolated moves are import-safe now;
70 modules can move in 12 dependency-closed waves. Fourteen remain blocked. The complete
proposed partition has nine direct boundary violations, six from the mixed root facade,
one from AllRootRestoration and two from TransferWorkLaw. Split terminal rate/flux wrappers
and facade exports before completing that partition. This is import safety, not a promise
that file/namespace/API changes require no downstream edits. No move was executed.

## TODO outcome

The strict positive-weight comparison and scalar-independent exact basis fixation are now
proved and belong in OVERVIEW. Remaining open work is the physical nonzero-reference and
competing-program/complete-cost admission, plus the reference handoff, ownership, deadlines
and class-event-to-service map. The TODO is rewritten around these exact premises, not marked
closed by replacing an execution argument with a scalar. No unconditional physical selection
or chronological sequence is claimed without its missing input.

## Validation

- Cheap weighted-support, three-order and symmetry-respecting handoff countertests pass.
  They were first run before Lean edits. The existing ckm_order_check.py also ran; its
  six-order/J/data output was used only as a comparison test.
- Individual `lake env lean -o ... NodeReferenceSelection.lean` passes. It reports a
  deprecated rewrite alias and unused simp-argument warnings, not proof errors.
- `lake env lean tools/check_reference_selection.lean` passes: seven named declarations
  use only propext, Classical.choice and Quot.sound; no later library is imported. The
  zero-amplitude robustness example also passes.
- Static import closure has 296 project modules, no ParticleFlavor/ParticleConstants/
  ParticleTransitions or composite dependency; the new module is exported by ParticleAction.
- flavor_split_audit.py reruns successfully with 84 classified modules, 14 isolated-safe,
  70 in 12 move waves and nine partition conflicts. An independent file/header comparison
  verifies exactly 84 of 84 source modules appear in the report.
- `git diff --check` and new-source prohibition checks pass. ParticleFlavor Lean source
  files are untouched. No file moves, full build or whole-tree audit were performed.
