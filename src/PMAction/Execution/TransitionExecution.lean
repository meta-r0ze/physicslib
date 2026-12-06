import PMAction.Execution.AdmittedExecution

/-!
# Transition: one admitted execution handing off to its products

TODO rows on decays and currents ask for "the transition between two admitted instances": decay
laws and external states (Decay), Q/B/L at vertices (EP), the charged-current contract (Flavor),
typed-sector admission for decay (KAutomaton). This module gives that shape once.

A transition has a `before` execution, `n` product executions, a handoff tick `handoff`, and a carry map
from the `before` substrate state to the products' states; each product starts at the carried
state (`carry_start`). The products are free: a bound set of products is one
`CompositeExecution` part.

* `AdmittedExecution.not_persists_of_missing`: an execution that lacks any one pillar does not
  persist (`six_necessary`, contrapositive). This is what makes `before` end: it is viable for a
  finite run, not forever.
* `ViableUntil`: robust viability for ticks `0 .. T` only (the first part of `Persists`, cut at `T`).
* `Holds`: `before` is viable until the handoff and every product persists.
* `history_viable`: then the joined history reads as viable at every tick: `before` up to the
  handoff, each product from it on.

Open (owed by each application): which pillar `before` lacks, the carry map from its own update,
and the quantities the carry conserves (charge, energy, reserve).
-/

noncomputable section
namespace PMAction.Execution
open PersistenceMechanics.PillarNecessity

variable {E : Type*} [NormedAddCommGroup E] {P : Type*} [ProtocolReading P]

/-- **Missing a pillar, an execution does not persist.** -/
theorem AdmittedExecution.not_persists_of_missing (x : AdmittedExecution E P)
    (h : ¬ (Capacity x.model ∧ Margin x.model ∧ Map x.model ∧ Protocol x.model ∧
      Toll x.model ∧ Governor x.model)) : ¬ x.Persists :=
  fun hp => h (x.six_pillars hp)

/-- Robust viability for ticks `0 .. T`. -/
def AdmittedExecution.ViableUntil (x : AdmittedExecution E P) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ delta : E, ‖delta‖ < x.model.radius → Viable x.model (perturb (x.model.trace t) delta)

/-- A persisting execution is viable until every tick. -/
theorem AdmittedExecution.viableUntil_of_persists (x : AdmittedExecution E P) (hp : x.Persists)
    (T : ℕ) : x.ViableUntil T :=
  fun t _ delta hd => hp.1 t delta hd

/-- A `before` execution handing off to `n` free products at tick `handoff`. -/
structure TransitionExecution (E : Type*) [NormedAddCommGroup E] (P : Type*) (n : ℕ) where
  before : AdmittedExecution E P
  products : Fin n → AdmittedExecution E P
  handoff : ℕ
  carry : before.Sub → ∀ i, (products i).Sub
  carry_start : ∀ i, (products i).start = carry (before.tick^[handoff] before.start) i

namespace TransitionExecution

variable {n : ℕ}

/-- `before` is viable until the handoff and every product persists. -/
def Holds (x : TransitionExecution E P n) : Prop :=
  x.before.ViableUntil x.handoff ∧ ∀ i, (x.products i).Persists

/-- Before the handoff, `before` reads as viable. -/
theorem before_viable (x : TransitionExecution E P n) (h : x.Holds) (t : ℕ) (ht : t ≤ x.handoff) :
    Viable x.before.model (x.before.read (x.before.tick^[t] x.before.start)) := by
  rw [← x.before.reads_trace t]
  simpa [perturb] using h.1 t ht 0 (by simpa using x.before.model.radius_pos)

/-- From the handoff on, each product reads as viable, starting at the carried state. -/
theorem product_viable (x : TransitionExecution E P n) (h : x.Holds) (i : Fin n) (t : ℕ) :
    Viable (x.products i).model ((x.products i).read
      ((x.products i).tick^[t] (x.carry (x.before.tick^[x.handoff] x.before.start) i))) := by
  rw [← x.carry_start i]
  exact (x.products i).trace_viable (h.2 i) t

/-- **The joined history is viable at every tick**: `before` up to the handoff, every product
from it on. -/
theorem history_viable (x : TransitionExecution E P n) (h : x.Holds) (t : ℕ) :
    (t ≤ x.handoff → Viable x.before.model (x.before.read (x.before.tick^[t] x.before.start))) ∧
      (x.handoff ≤ t → ∀ i, Viable (x.products i).model ((x.products i).read
        ((x.products i).tick^[t - x.handoff] (x.carry (x.before.tick^[x.handoff] x.before.start) i)))) :=
  ⟨x.before_viable h t, fun _ i => x.product_viable h i (t - x.handoff)⟩

/-- Every product has its six pillars. -/
theorem product_pillars (x : TransitionExecution E P n) (h : x.Holds) (i : Fin n) :
    Capacity (x.products i).model ∧ Margin (x.products i).model ∧ Map (x.products i).model ∧
      Protocol (x.products i).model ∧ Toll (x.products i).model ∧
        Governor (x.products i).model :=
  (x.products i).six_pillars (h.2 i)

end TransitionExecution
end PMAction.Execution
