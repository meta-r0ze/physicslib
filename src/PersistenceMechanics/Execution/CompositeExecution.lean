import PersistenceMechanics.Execution.AdmittedExecution
import PersistenceMechanics.ReversibleEncoding
import PersistenceMechanics.ImpedanceMatching

/-!
# Composite execution: admitted parts, a binding, and their interface

A system built from subsystems is "an instance whose components are admitted instances". This
module gives that shape once, for any substrate; every composite level of a tower (a heavy lepton
of lines, a hadron, an atom) instantiates it.

A composite has `n` parts, each an `AdmittedExecution E P` with no one-line restriction,
a binding Protocol reading
`binding : Q`, a record of the whole (`whole`), and an `Interface` governed by Paper III's three
nested rules:

* Capacity Partitioning: the interface's `overhead` per tick is paid from its own `capacity` (the
  cells it reserves) and the parts' slack (intake minus demand, `slack`); with one line per part
  the slack is at most `n pi` (`slack_le`), so a larger overhead needs the interface's own capacity
  (`own_capacity_needed`).
* Reversible Encoding: the composite reads its parts' labels relative to a reference part
  (`differences`), so only up to one global shift (`reads_up_to_shift`,
  `ReversibleEncoding.differences_eq_iff`); a single part reads no label
  (`single_part_reads_nothing`). An absolute label on the reference part (charge) fixes the shift
  (`reads_absolute`).
* Impedance Matching: the load at the boundary is within reserve (`Admissible`).

**The whole is a record too.** A composite with its own readout (a mass, labels) is a persisting
object, so by `PillarNecessity.six_necessary` it needs six pillars as an
object, not only in its parts. `whole` is that record: the composite's collective coordinates
(relative positions, channel amplitudes). A decay is a failure there with every part intact: an
open channel is a direction in which the whole has no room (`TransitionExecution`). Paper III's
three rules constrain the interface; they do not give the whole's record, so it is a separate
field (`not_persists_of_whole`, `whole_pillars`). The canonical `ofCoarse` constructor and
`WholeLinked` certificate in `Execution.InducedWhole` instead derive its substrate, tick and
start from a lumpable part readout and force the model trace to match that same execution.
Legacy field constructors do not carry this certificate automatically.

The state is the tuple of part states and the tick is the parts' ticks side by side
(`tick_iterate`). `Persists`: every part persists, the binding is coherent, the overhead fits the
slack, the boundary transfer is admissible, and the whole persists. Then `pillars` (six pillars in every part and the
binding present), `part_viable`, `unbound_not_persists`, `unbounded_overhead_not_persists` (an
overhead above every bound, such as an isolated source's field, `FluxShells`, sinks it) and
`transfer_admissible`. An application owes the binding, the overhead, the labels and the transfer
law from its own update.
-/

noncomputable section
namespace PersistenceMechanics.Execution
open PersistenceMechanics PersistenceMechanics.PillarNecessity

/-- The interface between a composite and its `n` parts (Paper III's three nested rules): the
overhead it adds per tick and its own capacity, the cells it occupies (Capacity Partitioning:
`sum w + sum h <= sum C` over every subsystem, the interface included), the parts' labels and a reference part
(Reversible Encoding: the composite reads labels relative to the reference), and the load at its
boundary with its transfer law (Impedance Matching). -/
structure Interface (n : ℕ) (G : Type*) where
  overhead : ℝ
  overhead_nonneg : 0 ≤ overhead
  capacity : ℝ
  label : Fin n → G
  ref : Fin n
  incident : ℝ
  reserve : ℝ
  source : ℝ
  load : ℝ

/-- `n` admitted parts, the Protocol reading that binds them, and their interface. -/
structure CompositeExecution (E : Type*) [NormedAddCommGroup E] (P Q : Type*) (n : ℕ)
    (G : Type*) where
  part : Fin n → AdmittedExecution E P
  binding : Q
  /-- The record of the whole: the composite's collective coordinates. -/
  whole : AdmittedExecution E P
  interface : Interface n G

namespace CompositeExecution

variable {E : Type*} [NormedAddCommGroup E] {P Q : Type*} {n : ℕ} {G : Type*}

/-- Canonical joint state, available before constructing a whole. -/
abbrev JointState (part : Fin n → AdmittedExecution E P) : Type := ∀ i, (part i).Sub

/-- Canonical side-by-side joint update. A physical interacting update needs its own
realization; coarse readout does not add interactions absent from this update. -/
def jointTick (part : Fin n → AdmittedExecution E P) : JointState part → JointState part :=
  fun s i => (part i).tick (s i)

def jointStart (part : Fin n → AdmittedExecution E P) : JointState part := fun i => (part i).start

/-- The composite substrate state: one state per part. -/
abbrev Sub (c : CompositeExecution E P Q n G) : Type := JointState c.part

/-- One composite tick: every part ticks. -/
def tick (c : CompositeExecution E P Q n G) : c.Sub → c.Sub := jointTick c.part

/-- The composite start: every part at its start. -/
def start (c : CompositeExecution E P Q n G) : c.Sub := jointStart c.part

/-- The composite trace is the parts' traces side by side. -/
theorem tick_iterate (c : CompositeExecution E P Q n G) (t : ℕ) (i : Fin n) :
    (c.tick^[t] c.start) i = (c.part i).tick^[t] (c.part i).start := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- The parts' slack: intake minus demand, summed. Interface overhead is additional demand,
paid from its own capacity and this slack; a total occupation must not be booked again as overhead. -/
def slack (c : CompositeExecution E P Q n G) : ℝ :=
  ∑ i, ((c.part i).model.intake - (c.part i).model.demand)

/-! ## Encoding: the composite reads its parts' labels relative to the reference -/

section Encoding
variable [AddCommGroup G]

/-- The labels the composite reads: each part's label relative to the reference part's. -/
def differences (c : CompositeExecution E P Q n G) : Fin n → G :=
  fun i => c.interface.label i - c.interface.label c.interface.ref

/-- **The composite reads its labels up to one global shift** (`ReversibleEncoding.differences_eq_iff`). -/
theorem reads_up_to_shift (c d : CompositeExecution E P Q n G)
    (href : c.interface.ref = d.interface.ref) :
    c.differences = d.differences ↔ ∃ g : G, ∀ i, c.interface.label i = d.interface.label i + g := by
  unfold differences
  rw [href]
  exact ReversibleEncoding.differences_eq_iff d.interface.ref _ _

/-- **An absolute reference label fixes the shift.** When the reference part's label is readable on
its own (an eigenvalue with an absolute zero, such as charge), equal differences give equal labels. -/
theorem reads_absolute (c d : CompositeExecution E P Q n G)
    (href : c.interface.ref = d.interface.ref) (hd : c.differences = d.differences)
    (habs : c.interface.label c.interface.ref = d.interface.label d.interface.ref) :
    c.interface.label = d.interface.label := by
  obtain ⟨g, hg⟩ := (reads_up_to_shift c d href).1 hd
  have e := hg c.interface.ref
  rw [habs, href] at e
  have h0 : g = 0 := by
    have hx : g = (d.interface.label d.interface.ref + g) - d.interface.label d.interface.ref := by
      abel
    rw [hx, ← e, sub_self]
  funext i
  rw [hg i, h0, add_zero]

/-- **A single part reads no label**: with no partner, the only difference is its own, zero. -/
theorem single_part_reads_nothing (c : CompositeExecution E P Q 1 G) : c.differences = 0 := by
  funext i
  simp [differences, Subsingleton.elim i c.interface.ref]

end Encoding

variable [ProtocolReading P] [ProtocolReading Q]

/-- Every part persists, the binding is coherent, the overhead is paid from the interface's own
capacity and the parts' slack (Capacity Partitioning), the boundary load is within reserve (Impedance Matching), and the whole persists. -/
def Persists (c : CompositeExecution E P Q n G) : Prop :=
  (∀ i, (c.part i).Persists) ∧ ProtocolReading.Coherent c.binding ∧
    c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      ImpedanceMatching.Admissible c.interface.incident c.interface.reserve c.interface.source
        c.interface.load ∧ c.whole.Persists

omit [ProtocolReading Q] in
/-- **Persisting parts leave nonnegative slack** (Capacity in each part). -/
theorem slack_nonneg (c : CompositeExecution E P Q n G) (h : ∀ i, (c.part i).Persists) :
    0 ≤ c.slack := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hc := capacity_necessary _ (h i)
  unfold Capacity at hc
  linarith

/-- **The whole has six pillars** in a persisting composite. -/
theorem whole_pillars (c : CompositeExecution E P Q n G) (hp : c.Persists) :
    Capacity c.whole.model ∧ Margin c.whole.model ∧ Map c.whole.model ∧
      Protocol c.whole.model ∧ Toll c.whole.model ∧ Governor c.whole.model :=
  c.whole.six_pillars hp.2.2.2.2

/-- **A whole that does not persist sinks the composite**, with every part intact (a decay). -/
theorem not_persists_of_whole (c : CompositeExecution E P Q n G) (h : ¬ c.whole.Persists) :
    ¬ c.Persists :=
  fun hp => h hp.2.2.2.2

/-- **A persisting composite:** six pillars in every part, and the binding present. -/
theorem pillars (c : CompositeExecution E P Q n G) (hp : c.Persists) :
    (∀ i, Capacity (c.part i).model ∧ Margin (c.part i).model ∧ Map (c.part i).model ∧
      Protocol (c.part i).model ∧ Toll (c.part i).model ∧ Governor (c.part i).model) ∧
      ProtocolReading.Present c.binding :=
  ⟨fun i => (c.part i).six_pillars (hp.1 i), ProtocolReading.necessary _ hp.2.1⟩

/-- Every part reads as viable at every composite tick. -/
theorem part_viable (c : CompositeExecution E P Q n G) (hp : c.Persists) (i : Fin n) (t : ℕ) :
    Viable (c.part i).model ((c.part i).read ((c.tick^[t] c.start) i)) := by
  rw [tick_iterate]
  exact (c.part i).trace_viable (hp.1 i) t

/-- **No binding, no composite.** -/
theorem unbound_not_persists (c : CompositeExecution E P Q n G)
    (h : ¬ ProtocolReading.Present c.binding) : ¬ c.Persists :=
  fun hp => h (ProtocolReading.necessary _ hp.2.1)

/-- **An overhead with no bound sinks the composite** (Capacity Partitioning; the overhead of an
isolated source is the field it must hold, `PersistenceMechanics.FluxShells`). -/
theorem unbounded_overhead_not_persists (c : CompositeExecution E P Q n G) (k : ℝ) (hk : 0 < k)
    (h : ∀ N : ℕ, k * N ≤ c.interface.overhead) : ¬ c.Persists := by
  intro hp
  obtain ⟨N, hN⟩ := exists_nat_gt ((c.interface.capacity + c.slack) / k)
  rw [div_lt_iff₀ hk] at hN
  have := h N
  linarith [hp.2.2.1]


/-- **Part/interface budget.** Interface overhead is additional to part demands.
This uses actual intakes for multi-line as well as single-line parts. The separately supplied
whole model is not linked by this inequality; its work ownership is an application obligation. -/
theorem total_demand_le_capacity (c : CompositeExecution E P Q n G) (hp : c.Persists) :
    c.interface.overhead + ∑ i, (c.part i).model.demand ≤
      c.interface.capacity + ∑ i, (c.part i).model.intake := by
  have h := hp.2.2.1
  rw [slack, Finset.sum_sub_distrib] at h
  linarith

omit [ProtocolReading P] [ProtocolReading Q] in
/-- Slack is bounded by the sum of the parts' admitted intake budgets.
For a part with `k i` lines, use `budget i = k i * pi`; semantic part count is not line count. -/
theorem slack_le_budgets (c : CompositeExecution E P Q n G) (budget : Fin n → ℝ)
    (hin : ∀ i, (c.part i).model.intake ≤ budget i)
    (hd : ∀ i, 0 ≤ (c.part i).model.demand) : c.slack ≤ ∑ i, budget i := by
  exact Finset.sum_le_sum fun i _ => by linarith [hin i, hd i]

/-- The interface's own capacity bound with arbitrary per-part intake budgets. -/
theorem own_capacity_needed_budgets (c : CompositeExecution E P Q n G) (hp : c.Persists)
    (budget : Fin n → ℝ) (hin : ∀ i, (c.part i).model.intake ≤ budget i)
    (hd : ∀ i, 0 ≤ (c.part i).model.demand) :
    c.interface.overhead - ∑ i, budget i ≤ c.interface.capacity := by
  have := c.slack_le_budgets budget hin hd
  linarith [hp.2.2.1]

omit [ProtocolReading P] [ProtocolReading Q] in
/-- Parts with intake at most `pi` per tick (one line each) and nonnegative demand leave at most
`n pi` of slack. -/
theorem slack_le (c : CompositeExecution E P Q n G) (hin : ∀ i, (c.part i).model.intake ≤ Real.pi)
    (hd : ∀ i, 0 ≤ (c.part i).model.demand) : c.slack ≤ n * Real.pi := by
  simpa using c.slack_le_budgets (fun _ => Real.pi) hin hd

/-- **An overhead above the parts' lines needs the interface's own capacity**: with one line per
part, a persisting composite has `capacity >= overhead - n pi`. -/
theorem own_capacity_needed (c : CompositeExecution E P Q n G) (hp : c.Persists)
    (hin : ∀ i, (c.part i).model.intake ≤ Real.pi) (hd : ∀ i, 0 ≤ (c.part i).model.demand) :
    c.interface.overhead - n * Real.pi ≤ c.interface.capacity := by
  simpa using c.own_capacity_needed_budgets hp (fun _ => Real.pi) hin hd

/-- The boundary transfer of a persisting composite is within its reserve. -/
theorem transfer_admissible (c : CompositeExecution E P Q n G) (hp : c.Persists) :
    ImpedanceMatching.Admissible c.interface.incident c.interface.reserve c.interface.source
      c.interface.load :=
  hp.2.2.2.1

end CompositeExecution
end PersistenceMechanics.Execution
