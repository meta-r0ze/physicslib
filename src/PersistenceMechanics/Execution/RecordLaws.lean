import PersistenceMechanics.Execution.CompositeExecution

/-! Joint consequences of persistence, independent of the local implementation. -/
namespace PersistenceMechanics.Execution.CompositeExecution
open PillarNecessity

/-- All active records, the accumulated partition over any horizon, exact
label reconstruction with reference metadata, and the load condition.
The whole is observed, never added to the parts' demand. -/
theorem record_laws {E P Q G : Type*} [NormedAddCommGroup E] [AddCommGroup G]
    [ProtocolReading P] [ProtocolReading Q] {n : ℕ}
    (c : CompositeExecution E P Q n G) (hp : c.Persists) (T : ℕ) :
    (∀ i, Capacity (c.part i).model ∧ Margin (c.part i).model ∧ Map (c.part i).model ∧
      Protocol (c.part i).model ∧ Toll (c.part i).model ∧ Governor (c.part i).model) ∧
    (Capacity c.whole.model ∧ Margin c.whole.model ∧ Map c.whole.model ∧
      Protocol c.whole.model ∧ Toll c.whole.model ∧ Governor c.whole.model) ∧
    ProtocolReading.Present c.binding ∧
    (T : ℝ) * c.interface.overhead + (∑ i, (T : ℝ) * (c.part i).model.demand) ≤
      (T : ℝ) * (c.interface.capacity + ∑ i, (c.part i).model.intake) ∧
    (∀ i, c.differences i + c.interface.label c.interface.ref = c.interface.label i) ∧
    ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
      c.interface.source c.interface.load := by
  refine ⟨(c.pillars hp).1, c.whole_pillars hp, (c.pillars hp).2, ?_, ?_,
    c.transfer_admissible hp⟩
  · rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (c.total_demand_le_capacity hp) (Nat.cast_nonneg T)
  · intro i
    exact sub_add_cancel _ _

end PersistenceMechanics.Execution.CompositeExecution
