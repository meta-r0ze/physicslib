import PersistenceMechanics.Execution.CompositeExecution
import PersistenceMechanics.StationaryNecessity

/-! Stationary parts attached to the canonical composite. This smallest sibling reuses the
host's binding, whole and Interface rather than defining a competing interface or composite
law. Stationary accounts have disjoint additional intake; sharing an existing host line must
instead be booked in that line's demand. The host's label reference is unchanged: admitting
stationary metadata into that encoding remains an application contract. These fields are
resource models. StationaryRealization below supplies the local substrate/tick/reserve link
separately; identifying its payload with a physical reference remains an application contract. -/
namespace PersistenceMechanics.Execution.CompositeExecution
open PersistenceMechanics PillarNecessity

structure WithStationaryParts (E : Type*) [NormedAddCommGroup E] (P Q : Type*)
    (n s : ℕ) (G : Type*) where
  host : CompositeExecution E P Q n G
  stationary : Fin s → StationaryNecessity.Model

namespace WithStationaryParts
variable {E : Type*} [NormedAddCommGroup E] {P Q G : Type*} {n s : ℕ}
variable [ProtocolReading P] [ProtocolReading Q]

def Persists (c : WithStationaryParts E P Q n s G) : Prop :=
  c.host.Persists ∧ ∀ i, StationaryNecessity.Persists (c.stationary i)

/-- No additional six-pillar obligation is imposed on a stationary part. -/
theorem stationary_pillars (c : WithStationaryParts E P Q n s G) (hp : c.Persists) (i : Fin s) :
    StationaryNecessity.Capacity (c.stationary i) ∧ StationaryNecessity.Toll (c.stationary i) :=
  StationaryNecessity.two_necessary _ (hp.2 i)

/-- Disjoint stationary resources and work are added once to the host's exact account. -/
theorem total_demand_le_capacity (c : WithStationaryParts E P Q n s G) (hp : c.Persists) :
    c.host.interface.overhead + ∑ i, (c.host.part i).model.demand +
      ∑ i, (c.stationary i).demand ≤
    c.host.interface.capacity + ∑ i, (c.host.part i).model.intake +
      ∑ i, (c.stationary i).intake := by
  have h := c.host.total_demand_le_capacity hp.1
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    StationaryNecessity.capacity_necessary _ (hp.2 i))
  exact add_le_add h hs
end WithStationaryParts
end PersistenceMechanics.Execution.CompositeExecution

namespace PersistenceMechanics.Execution
/-- An actual local substrate realizing a stationary resource model. No Map/Protocol model
is invented for the payload; the reference remains a locally frozen record. -/
structure StationaryRealization (model : StationaryNecessity.Model) where
  Sub : Type
  tick : Sub → Sub
  start : Sub
  reserveRead : Sub → ℝ
  reads_trace : ∀ t, model.reserve t = reserveRead (tick^[t] start)

namespace StationaryRealization
/-- A frozen payload with the stationary model's own clock/reserve trajectory. -/
def frozen (model : StationaryNecessity.Model) {A : Type} (payload : A) : StationaryRealization model where
  Sub := ℕ × A
  tick := fun s => (s.1+1,s.2)
  start := (0,payload)
  reserveRead := fun s => model.reserve s.1
  reads_trace := by
    intro t
    have h : (fun s : ℕ × A => (s.1+1,s.2))^[t] (0,payload) = (t,payload) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply',ih]
    rw [h]
end StationaryRealization

namespace CompositeExecution.WithStationaryParts
variable {E : Type*} [NormedAddCommGroup E] {P Q G : Type*} {n s : ℕ}

def JointState (c : WithStationaryParts E P Q n s G)
    (realize : ∀ i, StationaryRealization (c.stationary i)) : Type :=
  c.host.Sub × (∀ i, (realize i).Sub)

def jointStart (c : WithStationaryParts E P Q n s G)
    (realize : ∀ i, StationaryRealization (c.stationary i)) : JointState c realize :=
  (c.host.start, fun i => (realize i).start)

/-- Both host and each stationary payload update locally; no coarse state is consulted. -/
def jointTick (c : WithStationaryParts E P Q n s G)
    (realize : ∀ i, StationaryRealization (c.stationary i)) : JointState c realize → JointState c realize :=
  fun x => (c.host.tick x.1, fun i => (realize i).tick (x.2 i))
end CompositeExecution.WithStationaryParts
end PersistenceMechanics.Execution
