import PersistenceMechanics.Execution.CompositeExecution

/-!
# The E8 node as a composite of three class services

A node is a `PersistenceMechanics.Execution.CompositeExecution` of three parts, the three
carrier-class services indexed by `Fin 3`. Each part's label is its class index in `ZMod 3`
(`classLabel`). The reference part is an input `ref : Fin 3`; identifying it with the class-2 service
is the open adjacency item, not assumed here.

The three subsystems, with the existing theorems each owns:

* **K1 Service partition (Capacity Partitioning):** `MaximinRefresh` (balanced service,
  `every_quota_fits`, `adjacency_annotations`), `Components.joint_lift_iff` (packet-bank lifts),
  `RestWorkload.width_average`. Open: register ownership, stream naming, reference booking,
  workload × width.
* **K2 Record (Reversible Encoding):** `RingReceiver.tick_bijective`,
  `E8Action.CoherentComparisonRepair.prepared_uncompute`, `E8Action.Measurement.born`.
  Open: receiver contract, registration.
* **K3 Node boundary (Impedance Matching):** `E8Action.ReferenceNodeBoundary.equal_floating` (α/2
  per leg), `E8Action.NodeAmplitude.node_series`, `HandoffAdmittance.handoff_is_alpha`. Open:
  adjacency execution (class-1 path = one node entry and one exit; class-2 first slot = reference
  maintenance) and event transport.

Readings: the reference `ref`, the service labels (`classLabel`), the binding, the whole record,
the overhead, capacity, incident load and reserve are inputs. This module proves only the small
structural facts below.
-/

noncomputable section
namespace ParticleSubstrate.NodeInterface
open PersistenceMechanics.Execution
open PersistenceMechanics.PillarNecessity

/-- A service's class label in the carrier-class group. -/
def classLabel : Fin 3 → ZMod 3 := fun i => (i : ZMod 3)

variable {E : Type*} [NormedAddCommGroup E] {P Q : Type*}

/-- **A labelled node reads class differences from its reference.** -/
theorem node_differences (c : CompositeExecution E P Q 3 (ZMod 3)) (ref : Fin 3)
    (hlab : c.interface.label = classLabel) (href : c.interface.ref = ref) :
    c.differences = fun i => classLabel i - classLabel ref := by
  funext i
  simp [CompositeExecution.differences, hlab, href]

/-- **A node reads a class change only relative to its reference, never an absolute class.**
Two nodes with the same reference, whose labels differ by one common shift, read the same
differences. -/
theorem node_reads_relative (c d : CompositeExecution E P Q 3 (ZMod 3)) (g : ZMod 3)
    (hlab : c.interface.label = classLabel)
    (hshift : d.interface.label = fun i => classLabel i + g)
    (href : c.interface.ref = d.interface.ref) :
    c.differences = d.differences := by
  rw [CompositeExecution.reads_up_to_shift c d href]
  refine ⟨-g, fun i => ?_⟩
  rw [hlab, hshift]
  simp

/-- **An absolute reference label fixes the shift.** If the reference label is the same in both
nodes, equal differences give equal labels. -/
theorem node_reads_absolute_of_ref (c d : CompositeExecution E P Q 3 (ZMod 3))
    (href : c.interface.ref = d.interface.ref) (hd : c.differences = d.differences)
    (habs : c.interface.label c.interface.ref = d.interface.label d.interface.ref) :
    c.interface.label = d.interface.label :=
  CompositeExecution.reads_absolute c d href hd habs

/-- **A single service reads nothing.** A class change needs at least two services. -/
theorem one_service_reads_nothing (c : CompositeExecution E P Q 1 (ZMod 3)) :
    c.differences = 0 :=
  CompositeExecution.single_part_reads_nothing c

/-- **A persisting node pays its overhead from capacity plus slack.** -/
theorem node_capacity_needed [ProtocolReading P] [ProtocolReading Q]
    (c : CompositeExecution E P Q 3 (ZMod 3)) (hp : c.Persists)
    (hin : ∀ i, (c.part i).model.intake ≤ Real.pi)
    (hd : ∀ i, 0 ≤ (c.part i).model.demand) :
    c.interface.overhead - 3 * Real.pi ≤ c.interface.capacity :=
  c.own_capacity_needed hp hin hd

end ParticleSubstrate.NodeInterface
