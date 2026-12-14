# Induced whole: local dynamics, passive readout and local work

Baseline: main 3fbf37c2. Required sources read: AGENTS/SCOPE, PersistenceMechanics maps,
CompositeExecution, AdmittedExecution, StationaryParts, ReversibleEncoding, OperationalBilling,
and the reference_selection/node_execution reports. The user's local-only framing is part of
this result. No local update receives the coarse coordinate, and no whole controller or bill
is introduced. Unrelated concurrent Flavor edits are outside this task and commit.

## Result and scope

The generic induced-dynamics construction closes. The canonical CompositeExecution now has
an **ofCoarse constructor** and a **WholeLinked certificate**, not a second composite type.
The constructor derives the whole's substrate, tick and start from the parts' joint update
and coarse readout. It requires a physical read model whose trace is that same execution.
It does not derive arbitrary numerical pillar fields or migrate existing physical instances
without their missing readouts. Legacy independent-whole constructors remain uncertified;
they have not silently acquired a proof of coupling.

The stronger ownership inference in the original prompt is false without qualifications.
There is a canonical disjoint reporting partition of *supplied local occurrences* by whether
they move the coarse coordinate, but this is not a new causal owner or a controller. It does
not select the primitive inventory, prices or a physical reference/service word. Thus the
physical node instance remains gated; diagnostic counterexamples below show why its proposed
Born grain cannot be assumed autonomous.

## 1. Local quotient and uniqueness

CompositeExecution.JointState/jointTick/jointStart expose the existing canonical product
state/update/start before supplying a whole. Sub/tick/start read these same definitions;
behavior is unchanged. joint_tick_local proves that equal input state at part i gives equal
next state at i, regardless of every other part. Neither coarse nor whole is an input to it.
The induced update is a mathematical description of the readout, never a command executed by
sites or a global coordination rule.

In ReversibleEncoding:

- FiberConstant q v means equal coarse states have equal readings v.
- factor_iff proves such a reading factors uniquely through q when q is onto its declared
  carrier. It applies to costs, reserve, feedback and observations as well as dynamics.
- Lumpable step q is FiberConstant q (q composed with step).
- lumpable_iff_unique_update proves exactly the requested iff: lumpability iff a unique
  coarse update satisfies g(q x)=q(step x). inducedTick is that update.
- readout_iterate proves g^t(q x)=q(step^t x), without requiring onto.
- encoded_lumpable proves a full injective coarse-plus-metadata encoding is always autonomous.
  It does not make the coarse component alone autonomous or price the metadata.

Surjectivity is essential for uniqueness on an entire target type: the update on unobserved
labels is unconstrained. Use the observed image of q (and, where appropriate, an invariant
admitted joint-state carrier). The constructor takes this onto proof explicitly. It never
postulates how unreachable coarse labels evolve.

ofCoarse takes the admitted parts, binding, existing Interface, q, onto/lumpability proofs,
and a coarse physical read model with trace agreement. Its whole has state C, start q(start),
and tick inducedTick. ofCoarse_linked certifies the coupling; linked_trace reads the whole
model trace directly from the parts' joint trace. No independently supplied whole tick remains
in this construction. Proving lumpability is an obligation about the local rules; the API does
not modify those rules when the proof fails.

## 2. Smallest closed refinement of a grain

futureReadout step q x is the sequence n -> q(step^n x). future_lumpable proves it autonomous.
future_minimal proves that any other autonomous readout retaining q must retain all these
future readings too. Its observed image is therefore the coarsest autonomous **refinement
preserving the requested observations**, up to factorization. Without the preservation
requirement a constant readout would be a vacuous smallest answer.

This is a characterization, not a physical forecast register. It does not require a site to
compute future states, nor supply free infinite metadata. On a finite state space it is the
usual stable partition refinement; on an infinite space it may have no finite physical
representation or admitted persistent read model. For an operation family rather than one
fixed update, one needs equality of observations after every admitted operation word. The
physical family and capacity/tolerance contract must be specified before claiming a smallest
physical node record. No generator is selected by this construction.

If lumpability fails, there is no autonomous induced persistent whole at that grain **in the
specified deterministic record sense**: one coarse state would have two next states. Retaining
the necessary metadata/refining the grain is the remedy, not global feedback. This does not
claim that the underlying local parts stop persisting or rule out a record with memory.

## 3. Demand: a readout of local work, with no whole surcharge

For actual primitive occurrences o, with local before/after states x_o,y_o and paid local
price p_o, the whole's work over the window is

    W_q = sum p_o over occurrences with q(y_o) != q(x_o).

classifiedCycle uses precisely that Bool reporting tag, retaining the same operation type,
slots and prices. coarse_work_by_local_owner proves W_q is the sum of these coarse-changing
slices of the **original local owners'** work. classified_partition proves the coarse-changing
and coarse-preserving views are disjoint and their work totals equal the original total.
The whole has no additional operation, bill, controller or state access by a site.
The supplied before/after occurrences must still be proved to be the actual local primitive
realization of jointTick, including order/composition and completeness. A state-update function
alone does not determine that program: implementations with the same endpoint update can
have different intermediate coarse motion and work. The current composite fields do not
contain this primitive program.

Consequently the whole demand is the rate of this local subtotal on the common clock. With
uniform calibrated price c_a for each local owner and a common period T it has the canonical
OperationalClock.parentDemand form sum_a c_a*K_a^q/T, using the coarse-changing counts.
It is not in general sum of the unsliced part demands plus all interface work. Two executions
can have the same local scalar demands but allocate different fractions to coarse motion;
those totals alone cannot recover W_q. Interface work is another actual local owner/slice,
not an added whole charge. Nonnegative prices ensure W_q <= the complete local total, so an
admitted local capacity allocation bounds this demand without reserving a second budget.

OperationalBilling's existing accounts_total/parentDemand APIs provide the accounting.
parent_action_eq_phase can be applied to the coarse-changing subinventory if a further
identification with phase is wanted: actual inventory completeness, common currency/clock,
calibrated prices and local conserved phase/work debt with bounds remain its premises.
That phase identity is not a prerequisite for defining W_q and does not come from lumpability.
No duplicate billing theorem or cKf definition is introduced.

If the demand must itself be predictable from the coarse state alone, its local-work reading
must be FiberConstant on q's fibres (factor_iff is the exact criterion). A lumpable state update
need not satisfy that cost condition. One may preserve both observations and work in the
initial readout before taking the minimal closed refinement. This is still a passive reading.

### Operation grain and metadata

metadata_changes_of_coarse_preserved links K2 injectivity to the reporting partition: a changed
joint state preserving q must change metadata. But a q-changing operation can also change
metadata, and a paid occurrence can leave both unchanged. Thus “only metadata moves” is not
the complement in general. Inert/refresh work stays with its original local owner and receives
the coarse-preserving tag; it is never silently free. A pair of paid q-changing operations may
return the coarse coordinate to its initial value. The occurrence-level subtotal therefore
cannot be inferred just from endpoint displacement. The primitive clock, intermediate local
states and observation grain must be the admitted ones.

The supplied read-model demand is **not yet certified as W_q/T by ofCoarse itself**:
CompositeExecution has no complete primitive-cost inventory to derive that identification.
Even trace agreement only fixes the net reserve drift: increasing both Model.intake and
Model.demand by the same positive amount leaves its reserve trace and coarse dynamics
unchanged. Hence no unique physical demand follows from that trace. The proved local-work
subtotal is the required demand reading; a physical use of the constructor must identify its
model with it, not admit a second bill. This is an explicit remaining model/primitive-work
premise, not claimed as a completed billing derivation.

## 4. Six pillars: what transfers

Lumpability plus the parts' pillar propositions does not automatically produce the whole's
PillarNecessity.Model or its robust persistence. The constructor forces trace consistency but
still requires physical model realizability. That model class also assumes constant intake/
demand and positive record drift; some induced readouts are stationary and instead belong to
StationaryNecessity. Do not manufacture positive drift merely to fit a six-pillar constructor.

| Whole pillar | Consequence / required extra identification |
| --- | --- |
| Capacity | The nonnegative coarse-changing local subtotal is bounded by the complete local work. To make this Model.Capacity, identify its intake/reserve and demand with that actual local budget/readout. Existing part/interface allocation supplies the resource inequality, not the missing cost-to-grain map. |
| Margin | Does not follow from fibre equality. Need a coarse viable neighbourhood/topology and a map of admitted local disturbances; a discontinuous/readout collapse may destroy a positive robustness radius. Trace membership alone is weaker than Margin. |
| Map | Need the actual retained record, drift, tolerance and locally executed restoration reading. Parts' Map gains need not be a gain on q; a stationary grain need not have the positive drift of this model class. |
| Protocol | Need the whole protocol as a retained reading of the locally coherent binding/update. A static supplied binding or arbitrary quotient does not identify that readout or its coupling. |
| Toll | A positive floor carries to the readout if each coarse step is the same physical local tick (or a specified positive tick group). This is clock inheritance, not a new whole service. Lumpability alone does not choose time units or admitted clocks. |
| Governor | Bounded local/joint feedback carries when the selected observable descends through q and its bound is preserved. Unitarity can provide a local norm invariant; q alone does not identify it with the whole feedback reading. |

## 5. Node diagnostics; no forced instance

Parts 1–2 close state quotienting and local-work classification, not the physical local
inventory/price/read-model admission. The node instance is therefore gated. In particular,
WithStationaryParts currently attaches StationaryNecessity resource models, not a substrate
state/tick/readout for its reference amplitude. The three physical service executions and
reference-state map must be supplied parametrically from local rules; no selected H is needed,
but scalar budgets/Born weights are not that joint execution.

There are two distinct cheap failures:

1. **Strictly local rules:** two amplitudes advance as (a,b)->(a,i*b), independently. The
   interference readout |a+b|^2/2 agrees on (1,i)/sqrt(2) and (1,-i)/sqrt(2), then becomes
   respectively 0 and 1. Hence no autonomous persistent whole at this interference grain for
   these rules. A closed refinement must retain the missing relative-phase information;
   futureReadout gives the smallest refinement preserving these observations for this rule.
2. **NodeRecord's Born weights are not generically autonomous:** embed H_2 in the complement
   of a fixed class reference, U=1 direct-sum H_2. V=U and V'=diag(1,1,-1)V have identical
   entrywise Born matrices. The same next left passage U maps them to identity and a
   complementary swap, with different next Born matrices. They are reference-fixing one-class
   unitaries. This refutes closure from those algebraic admissions alone, not a claim that
   this particular passage is the selected physical node rule. A local part may have such
   internal coherent state without reading another part.

For amplitude states, the pure-state density matrix (ray) is a sufficient coherent readout:
rho evolves by U*rho*U*. For cumulative operator records under left passages, ordered column
ray/projector data suffice; independent column phases are unobservable in future Born matrices.
Neither is declared the smallest physical node record without its admitted operation family.
For a fixed rule the future-observation quotient may be smaller. Extra local dephasing/reset
rules could also close a population grain, but must be derived, not inserted as a controller.
NodeAction is not re-expressed on a nonexistent Born quotient, and no node generator is chosen.

## 6. Nucleon and nucleus

Both can use ofCoarse once actual local part/reference states, updates, primitive occurrences
and physical collective readout are given. Prove fibre preservation from those local rules;
where it fails, retain the necessary relative spin/colour/phase/reference metadata. Identify
the whole demand with coarse-changing local work, never a second mass/whole bill. Fund negative
ledger savings as removed/shared local work rather than negative primitive prices.

For the nucleon, specify the joint held orientation, cone/reference reading, local boundary
and binding work, common clock, robust viable set and model trace. For the nucleus/N1, specify
the local nucleon configuration, isotope/spin/isospin and spatial readout, locally held boundary
and reference dynamics, and coarse observation grain. Centre-of-mass or global energy feedback
must not be imposed on the sites. In both cases the key missing proofs are local-rule
lumpability, cost/readout adequacy and the physical pillar model, not a whole controller.

## Validation

- Cheap deterministic/Markov, cost, local-phase and reference-fixing Born/density tests
  pass. The initial tests preceded Lean edits; later local-rule refinements were also tested.
- Targeted `lake env lean -o ...` checks pass for CompositeExecution and InducedWhole.
- Existing StationaryParts and TransitionExecution pass individual `lake env lean` checks
  against the refactored canonical joint state/tick/start; no schema or behavior change is
  made to their existing constructors.
- `lake env lean tools/check_induced_whole.lean` passes: all 26 declarations originating in
  InducedWhole depend only on propext, Classical.choice and Quot.sound, with no substrate or
  application library imported.
- Changed-proof source prohibitions and scoped `git diff --check` pass. Only this task's
  paths are committed; unrelated staged/working Flavor edits are preserved. No full build,
  whole-tree audit, fabricated instance migration or physical node generator selection.

