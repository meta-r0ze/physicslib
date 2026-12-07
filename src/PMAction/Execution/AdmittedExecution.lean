import PersistenceMechanics.PillarNecessity

/-!
# Admitted execution: a substrate execution read as a six-pillar model

Across the tower, items that ask for an "admitted", "occupied" or "executed" object all ask for
the same thing: an instance of `PersistenceMechanics.PillarNecessity.Model` built from the
system's own substrate execution, with `Persists` proved (PMAction OVERVIEW, "Execution"). This module
fixes the shape of such an instance. The local admission rule for the update's factors (unitary,
local, priced) is `PMAction.Admission`; a unitary update is what closes Governor
(`PersistenceMechanics.UnitaryPillars.feedback_governor`).

An admitted execution has a substrate state type, a tick update, an occupied start state and a
reading of each substrate state as a six-pillar `State`. The reading must follow the model's step
equations: the model's trace is the reading of the iterated tick (`reads_trace`). Nothing about the
substrate is assumed here; each application supplies the state, the update and the reading, and
each model field (intake, viable set, reference and drift, Protocol, tick floor, gain) is then a
reading of a substrate quantity that the application owes a source for. The Protocol reading `P` is
a parameter: a unitary substrate uses `UnitaryPillars.UnitaryProtocol` (two components of a
Hermitian generator; coherence forces the coupling).

* `AdmittedExecution`: the structure.
* `AdmittedExecution.Persists`: persistence of the read model.
* `six_pillars`: a persisting admitted execution has all six pillars
  (`PillarNecessity.six_necessary`).
* `trace_viable`: every state of the execution reads as viable.
-/

noncomputable section
namespace PMAction.Execution
open PersistenceMechanics.PillarNecessity

/-- A substrate execution read as a six-pillar model. -/
structure AdmittedExecution (E : Type*) [NormedAddCommGroup E] (P : Type*) where
  /-- Substrate states. -/
  Sub : Type
  /-- One tick of the substrate update. -/
  tick : Sub → Sub
  /-- The occupied start state. -/
  start : Sub
  /-- The six-pillar reading of a substrate state. -/
  read : Sub → State E
  /-- The model whose trace is the reading. -/
  model : Model E P
  /-- The model's trace is the reading of the iterated tick. -/
  reads_trace : ∀ t, model.trace t = read (tick^[t] start)

variable {E : Type*} [NormedAddCommGroup E] {P : Type*} [ProtocolReading P]

/-- The execution persists when its read model persists. -/
def AdmittedExecution.Persists (x : AdmittedExecution E P) : Prop :=
  PersistenceMechanics.PillarNecessity.Persists x.model

/-- **A persisting admitted execution has all six pillars.** -/
theorem AdmittedExecution.six_pillars (x : AdmittedExecution E P) (hp : x.Persists) :
    Capacity x.model ∧ Margin x.model ∧ Map x.model ∧ Protocol x.model ∧ Toll x.model ∧
      Governor x.model :=
  six_necessary x.model hp

/-- Every state the execution reaches reads as viable. -/
theorem AdmittedExecution.trace_viable (x : AdmittedExecution E P) (hp : x.Persists) (t : ℕ) :
    Viable x.model (x.read (x.tick^[t] x.start)) := by
  rw [← x.reads_trace t]
  exact viable_at x.model hp t

end PMAction.Execution
