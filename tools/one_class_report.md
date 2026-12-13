# One-class reference node law

Baseline: main `a24a406`. Read AGENTS, SCOPE, KA TODO, tools/node_laws_report,
PersistenceSelections part 3 and the E8Action overview, NodeLaws, Flavor maps and CKM.
The cheap tests in tools/one_class_tests.py ran before Lean edits. No numbers or orders changed.

## Premise check

The previous Sites/Fin-3 objection was too broad: PersistenceSelections.robust_iff already
works on Fin 3. The new **robust_fixed_iff** applies it directly to X=U-I:

    U fixes every independently phased copy of u
      iff every column on support(u) is the corresponding identity column.

This is an exact finite-update bridge without selecting a generator or requiring a Sites
lift. Physical use still needs the independent-class-phase Margin disturbance contract;
unitarity and fixing a single u are weaker than fixing every phased copy.

**class_exchange_split** proves A=diag(A_ii)+(A-diag(A_ii)) with zero exchange diagonal for
any class matrix. The diagonal entries of a finite update need not be unit phases: a real
rotation has diagonal (1,c,c), |c|<1. Thus a general finite node unitary cannot be a sum of a
unit-phase diagonal and a strictly off-diagonal exchange. A generator's real diagonal energies
exponentiate to phases, but exponentiating a sum does not add those phases to the old exchange.
None of that obstructs robust_fixed_iff: robust_iff permits arbitrary X, including U-I.

ReferenceClassHop supplies the native class-indexed wall-generator action under conserving
block/on-site hypotheses, with the reference kernel eliminating the wall term. It is a valid
conditional native-exchange application; it does not identify every finite transfer U with
that generator. No such identification is assumed here.

## Economy and the exact remaining premise

The three cited formal theorems establish robustness and incidence: support on two or more
classes touches every exchange, while one class spares the opposite exchange. They do not
define reference candidate programs, a price/minimizer, or a formal Economy selection theorem.
The source's “Margin then Economy” conclusion is a reading: all native exchanges touching
support are routed/suppressed, and additional routed exchanges cost strictly more.

To turn this into physical singleton selection requires admissible competing suppression
programs, complete positively priced work and their strict cost comparison. The existing
E8Constants.ReferenceEconomy model prices reserved carrier types and served sectors; it is
not this class-exchange suppression price without an additional work identification. Shared work or
candidate restrictions could change that comparison. No invented support-cardinality price
is substituted for those operations. The E8Action overview now qualifies its selection claim
accordingly; the existing robustness/incidence theorems are unchanged.

Robustness alone does not select one class: X=0 admits every u, U=I fixes every phased u, and
a diagonal U with two diagonal entries 1 robustly fixes two-class references. Singleton support
also gives z*e_r, not literally e_r. Normalization gives |z|=1; choosing e_r additionally fixes
a global-phase representative. Without normalization, 2e_r is a counterexample to the literal
basis-vector claim. Thus physical “robust cheapest reference=e_r” remains conditional on these
named admissions, while the block law below is exact and independent of selection.

## KA law

**OneClassNode U r** means U is unitary and fixes e_r. **one_class_node** proves:

- U(j,r)=delta(j,r), the identity reference column;
- U(r,j)=delta(j,r), the identity reference row forced by unitarity;
- the 2x2 **referenceBlock U r**, indexed by r.succAbove, is unitary.

This is exactly 1 direct-sum U(2), after placing r first. It proves complex amplitudes and
the complementary unitary, beyond the existing born_reference_column probability statement.
It does not claim the physical reference has been selected. Degenerate U=I is included.
The native robust_iff exchange application is also exposed without changing its assumptions.

## Flavor factors

| Existing factor | Fixed reference class | Active pair | Existing transfer-class name |
| --- | ---: | --- | ---: |
| rot23 | 0 | 1,2 | 2, reference wall |
| rot13 | 1 | 0,2 | 1, other wall |
| rot12 | 2 | 0,1 | 0, in cycle |

**rot23_one_reference**, **rot13_one_reference**, **rot12_one_reference** prove OneClassNode
for the unchanged factors under their existing circle/unit-phase hypotheses. KA's law then
supplies each factor's block form. **ckm_one_reference_product** combines those instances with
the unchanged ckm_eq_product. Flavor imports KA, never the reverse. CKM docstrings cite this
law and distinguish stationary reference indices from transfer labels. No angle, phase,
comparison constant, bound or matrix entry is changed.

These are algebraic one-reference transitions, not a derivation of their angles, primitive
routing or physical chronological composition. The general U(2) complement also contains
more transformations than these particular rotation formulas. The factors fix different
references and need not have any common fixed reference in their product. Physical composition
therefore needs a reference handoff/local-frame identification; it is not three operations
already proved to preserve one global stationary reference.

## “Place of class 1”

The written product is rot23 * rot13 * rot12. Rightmost acts first, giving **reference order
2 -> 1 -> 0**, corresponding to existing **transfer labels 0 -> 1 -> 2**. Class 1 is the same
middle label in both conventions, but the outer labels are reversed. ckm_eq_product verifies
the supplied parametrization's order; it does not derive that order from a physical schedule.

serviceTime/service_successor order actual active opportunities. They still do not assign
each transition's preparation, entry, exchange, restoration and exit to those opportunities.
The reference-class/transfer-class/service map, reference booking and causal deadlines must
select the sequence. Existing forward-composition constraints may restrict allowed orders;
the schedule alone does not select class 1's placement. No order is chosen to match data.

## Cleanups and scope

Deleted ringAxes, ring_lap_const, ring_source_neutral, their audit entries, the unused
ResponseLaw import and current map claims. The generic tripled temporal ring carried no
node-specific transport content. Renamed residualClock to **availableFraction** with no alias;
ledger still proves 32 booked, 11 available, fraction 11/43. Historical node_laws_report.md
records a24a406 and is not silently rewritten. Updated KA/Flavor OVERVIEW and open TODOs.

The result closes the conditional block-form/CKM-factor connection and the finite robustness
bridge. Physical Economy reference selection and chronological event placement remain open
for the precise reasons above, rather than on a blanket dimension or generator objection.

## Validation

- Cheap random U(2), single/two-class robustness, finite fixed-reference and CKM fixed-vector
  tests pass; they ran before Lean changes and were rerun after the final changes.
- Targeted `lake env lean -o ...` checks pass for NodeLaws and CKM. They report only unused
  simp-argument warnings, with no proof errors or disabled checks.
- `lake env lean tools/check_one_class.lean` passes for all seven new bridge/block/Flavor
  declarations: only propext, Classical.choice and Quot.sound are used.
- `lake env lean tools/check_node_laws.lean` passes for the remaining 16 selected KA laws,
  with no prohibited later-library imports. Static NodeLaws source closure has 294 project
  modules and no later library; the dependency direction is Flavor reading KA.
- All CKM `def` bodies compare unchanged against the baseline, after excluding comments.
  Source prohibition checks and `git diff --check` pass. No full build or whole-tree audit
  was run.
