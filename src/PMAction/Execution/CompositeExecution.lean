import PMAction.Execution.AdmittedExecution

/-!
# Composite execution: admitted parts held by a binding Protocol

Several TODO rows ask for "an instance whose components are admitted instances": the proton and
neutron cones (Hadrons), meson cell budgets (Hadrons), `System` and `SystemTower` (Atoms). This
module gives that shape once.

A composite has `n` parts, each an `AdmittedExecution E P`, and one binding Protocol reading
`binding : Q` (for example a `UnitaryPillars.UnitaryProtocol` between two parts). Its substrate
state is the tuple of part states and its tick is the parts' ticks side by side (`tick_iterate`).

`Persists`: every part persists and the binding is coherent. Then:

* `pillars`: every part has its six pillars and the binding is present (for a unitary binding: its
  coupling is nonzero). A bound composite needs the exchange between its parts.
* `part_viable`: every part reads as viable at every tick of the composite.
* `unbound_not_persists`: a binding that is not present cannot hold the composite.

The binding acts on the parts' relative phase, not on their own readings: the part models are
unchanged. An application owes the binding reading (its drives and coupling) from the parts'
own update. Substrate-independent apart from `AdmittedExecution`.
-/

noncomputable section
namespace PMAction.Execution
open PersistenceMechanics.PillarNecessity

/-- `n` admitted parts and the Protocol reading that binds them. -/
structure CompositeExecution (E : Type*) [NormedAddCommGroup E] (P Q : Type*) (n : ℕ) where
  part : Fin n → AdmittedExecution E P
  binding : Q

namespace CompositeExecution

variable {E : Type*} [NormedAddCommGroup E] {P Q : Type*} {n : ℕ}

/-- The composite substrate state: one state per part. -/
abbrev Sub (c : CompositeExecution E P Q n) : Type := ∀ i, (c.part i).Sub

/-- One composite tick: every part ticks. -/
def tick (c : CompositeExecution E P Q n) : c.Sub → c.Sub := fun s i => (c.part i).tick (s i)

/-- The composite start: every part at its start. -/
def start (c : CompositeExecution E P Q n) : c.Sub := fun i => (c.part i).start

/-- The composite trace is the parts' traces side by side. -/
theorem tick_iterate (c : CompositeExecution E P Q n) (t : ℕ) (i : Fin n) :
    (c.tick^[t] c.start) i = (c.part i).tick^[t] (c.part i).start := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

variable [ProtocolReading P] [ProtocolReading Q]

/-- Every part persists and the binding is coherent. -/
def Persists (c : CompositeExecution E P Q n) : Prop :=
  (∀ i, (c.part i).Persists) ∧ ProtocolReading.Coherent c.binding

/-- **A persisting composite:** six pillars in every part, and the binding present. -/
theorem pillars (c : CompositeExecution E P Q n) (hp : c.Persists) :
    (∀ i, Capacity (c.part i).model ∧ Margin (c.part i).model ∧ Map (c.part i).model ∧
      Protocol (c.part i).model ∧ Toll (c.part i).model ∧ Governor (c.part i).model) ∧
      ProtocolReading.Present c.binding :=
  ⟨fun i => (c.part i).six_pillars (hp.1 i), ProtocolReading.necessary _ hp.2⟩

/-- Every part reads as viable at every composite tick. -/
theorem part_viable (c : CompositeExecution E P Q n) (hp : c.Persists) (i : Fin n) (t : ℕ) :
    Viable (c.part i).model ((c.part i).read ((c.tick^[t] c.start) i)) := by
  rw [tick_iterate]
  exact (c.part i).trace_viable (hp.1 i) t

/-- **No binding, no composite.** -/
theorem unbound_not_persists (c : CompositeExecution E P Q n)
    (h : ¬ ProtocolReading.Present c.binding) : ¬ c.Persists :=
  fun hp => h (ProtocolReading.necessary _ hp.2)

end CompositeExecution
end PMAction.Execution
