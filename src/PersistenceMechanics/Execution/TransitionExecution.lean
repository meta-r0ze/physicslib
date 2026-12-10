import PersistenceMechanics.Execution.AdmittedExecution
import PersistenceMechanics.Execution.CompositeExecution

/-!
# Transition: one admitted execution handing off to its products

Decays and currents are "the transition between two admitted instances". This module gives that
shape once, for any substrate.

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
* Decay chains: a product that decays is the `before` of its own transition, so it need only be
  viable until that transition's handoff (`HoldsUntil`, `ChainHolds`; `holdsUntil_of_holds`,
  `ChainHolds.product_viableUntil`). `Holds` is the case where every product persists.

Heavy objects are composites, not records (on a substrate whose single record has a bounded
capacity), so they are `CompositeExecution`s. `CompositeTransition` is the same shape with a composite `before`:
every part and the whole are viable until the handoff (`CompositeExecution.ViableUntil`), and
`CompositeTransition.history_viable` joins every part's history to every product's.
`CompositeExecution.not_persists_of_part`: a composite with a failing part does not persist.

Open (owed by each application): which pillar `before` lacks (for a composite: which part, or the
binding or the interface), the carry map from its own update, and the quantities the carry conserves
(charge, energy, reserve).
-/

noncomputable section
namespace PersistenceMechanics.Execution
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

/-- **A transition whose products need only last until their own handoffs** `life i`. -/
def HoldsUntil (x : TransitionExecution E P n) (life : Fin n → ℕ) : Prop :=
  x.before.ViableUntil x.handoff ∧ ∀ i, (x.products i).ViableUntil (life i)

/-- `Holds` gives `HoldsUntil` for every choice of product lifetimes. -/
theorem holdsUntil_of_holds (x : TransitionExecution E P n) (h : x.Holds) (life : Fin n → ℕ) :
    x.HoldsUntil life :=
  ⟨h.1, fun i => (x.products i).viableUntil_of_persists (h.2 i) (life i)⟩

/-- **A two-step chain**: product `j` of `x` is the `before` of `y`; the other products persist and
`y` holds. -/
def ChainHolds (x : TransitionExecution E P n) (j : Fin n) {m : ℕ} (y : TransitionExecution E P m)
    (_hy : y.before = x.products j) : Prop :=
  x.before.ViableUntil x.handoff ∧ (∀ i, i ≠ j → (x.products i).Persists) ∧ y.Holds

/-- **In a chain the decaying product is viable until its own handoff.** -/
theorem ChainHolds.product_viableUntil (x : TransitionExecution E P n) (j : Fin n) {m : ℕ}
    (y : TransitionExecution E P m) (hy : y.before = x.products j) (h : x.ChainHolds j y hy) :
    (x.products j).ViableUntil y.handoff := by
  rw [← hy]
  exact h.2.2.1

end TransitionExecution
/-! ## Transitions from a composite -/

namespace CompositeExecution

variable {Q : Type*} {k : ℕ} {G : Type*}

/-- Every part and the whole robustly viable for ticks `0 .. T`. -/
def ViableUntil (c : CompositeExecution E P Q k G) (T : ℕ) : Prop :=
  (∀ i, (c.part i).ViableUntil T) ∧ c.whole.ViableUntil T

/-- **A failing part sinks the composite.** -/
theorem not_persists_of_part [ProtocolReading Q] (c : CompositeExecution E P Q k G) (i : Fin k)
    (h : ¬ (c.part i).Persists) : ¬ c.Persists :=
  fun hp => h (hp.1 i)

/-- A persisting composite is viable until every tick. -/
theorem viableUntil_of_persists [ProtocolReading Q] (c : CompositeExecution E P Q k G)
    (hp : c.Persists) (T : ℕ) : c.ViableUntil T :=
  ⟨fun i => (c.part i).viableUntil_of_persists (hp.1 i) T,
    c.whole.viableUntil_of_persists hp.2.2.2.2 T⟩

end CompositeExecution

/-- A composite `before` handing off to `n` free products at tick `handoff`. -/
structure CompositeTransition (E : Type*) [NormedAddCommGroup E] (P Q : Type*) (k : ℕ) (G : Type*)
    (n : ℕ) where
  before : CompositeExecution E P Q k G
  products : Fin n → AdmittedExecution E P
  handoff : ℕ
  carry : before.Sub → ∀ j, (products j).Sub
  carry_start : ∀ j, (products j).start = carry (before.tick^[handoff] before.start) j

namespace CompositeTransition

variable {Q : Type*} {k : ℕ} {G : Type*} {n : ℕ}

/-- Every part of `before` is viable until the handoff and every product persists. -/
def Holds (x : CompositeTransition E P Q k G n) : Prop :=
  x.before.ViableUntil x.handoff ∧ ∀ j, (x.products j).Persists

/-- Before the handoff, every part reads as viable on the composite trace. -/
theorem part_viable (x : CompositeTransition E P Q k G n) (h : x.Holds) (i : Fin k) (t : ℕ)
    (ht : t ≤ x.handoff) :
    Viable (x.before.part i).model
      ((x.before.part i).read ((x.before.tick^[t] x.before.start) i)) := by
  rw [CompositeExecution.tick_iterate, ← (x.before.part i).reads_trace t]
  simpa [perturb] using h.1.1 i t ht 0 (by simpa using (x.before.part i).model.radius_pos)

/-- From the handoff on, each product reads as viable, starting at the carried state. -/
theorem product_viable (x : CompositeTransition E P Q k G n) (h : x.Holds) (j : Fin n) (t : ℕ) :
    Viable (x.products j).model ((x.products j).read
      ((x.products j).tick^[t] (x.carry (x.before.tick^[x.handoff] x.before.start) j))) := by
  rw [← x.carry_start j]
  exact (x.products j).trace_viable (h.2 j) t

/-- **The joined history is viable at every tick**: every part of `before` up to the handoff,
every product from it on. -/
theorem history_viable (x : CompositeTransition E P Q k G n) (h : x.Holds) (t : ℕ) :
    (t ≤ x.handoff → ∀ i, Viable (x.before.part i).model
      ((x.before.part i).read ((x.before.tick^[t] x.before.start) i))) ∧
      (x.handoff ≤ t → ∀ j, Viable (x.products j).model ((x.products j).read
        ((x.products j).tick^[t - x.handoff] (x.carry (x.before.tick^[x.handoff] x.before.start) j)))) :=
  ⟨fun ht i => x.part_viable h i t ht, fun _ j => x.product_viable h j (t - x.handoff)⟩

/-- A persisting composite and persisting products give a holding transition. -/
theorem holds_of_persists [ProtocolReading Q] (x : CompositeTransition E P Q k G n)
    (hb : x.before.Persists) (hp : ∀ j, (x.products j).Persists) : x.Holds :=
  ⟨x.before.viableUntil_of_persists hb x.handoff, hp⟩

end CompositeTransition
end PersistenceMechanics.Execution
