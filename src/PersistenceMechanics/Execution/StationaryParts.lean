import PersistenceMechanics.Execution.CompositeExecution
import PersistenceMechanics.StationaryNecessity

/-! Stationary parts attached to the canonical composite. This smallest sibling reuses the
host's binding, whole and Interface rather than defining a competing interface or composite
law. Stationary accounts have disjoint additional intake; sharing an existing host line must
instead be booked in that line's demand. The host's label reference is unchanged: admitting
stationary metadata into that encoding remains an application contract. These fields are
resource models, not stationary amplitude substrate/tick/readout data; an induced physical
whole needs that local execution link separately. -/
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
