import PersistenceMechanics.PillarNecessity
import PersistenceMechanics.FloorSelection
import PersistenceMechanics.CapacityPartitioning
import PersistenceMechanics.OperationalBilling

/-!
# What selection must supply to bound reserve

`FloorSelection.Selected` minimizes a supplied price over persisting options. Here the price
is **intake**, with one fixed necessary demand across the candidate family. The additional
`htrim` premise says every strict surplus admits a cheaper persisting alternative. No pillar,
Economy ranking or finite register cardinality establishes this alternative. Discrete supplies
may have an unavoidable surplus; minimizing spent work instead has the wrong direction.

Under these premises the exact `PillarNecessity.Model.reserve_step` has zero drift, so reserve
is bounded by its initial value. The operational-action corollary still requires that very
reserve to be the cycle-boundary work debt in the same currency, and requires the local phase
recurrence. This identification is not inferred from matching names or scalar bounds. A store
with discarded surplus does not have the model's exact reserve recurrence.
-/

namespace PersistenceMechanics.ReserveSelection
open PillarNecessity

variable {I E P : Type*} [NormedAddCommGroup E] [ProtocolReading P]
/-- An actual finite bound on the conserved reserve also forces balance. Capacity alone
is only a lower bound, and a finite register is not this hypothesis without a reserve readout.
The exact model recurrence excludes loss, discarded supply and overflow. -/
theorem finite_reserve_balances (r : Model E P) (hp : Persists r) (C : ℝ)
    (hstore : ∀ n, (r.trace n).reserve ≤ C) : r.intake = r.demand := by
  have hstep : ∀ n, (r.trace (n+1)).reserve =
      (r.trace n).reserve + (r.intake - r.demand) := by
    intro n
    rw [r.reserve_step]
    ring
  have hb := CapacityPartitioning.queue_absolute_bound
    (fun n => (r.trace n).reserve) (r.intake - r.demand) C hstep
    (fun n => ⟨(viable_at r hp n).1, hstore n⟩)
  exact sub_eq_zero.mp (CapacityPartitioning.bounded_backlog_zero_drift
    (r.trace 0).reserve (r.intake - r.demand) C hb)

variable (m : I → Model E P) (required : ℝ)

/-- Capacity supplies the price floor; selection attains it only with surplus undercutting.
This prices supplied intake, not spent action or the number of unoccupied levels. -/
theorem selected_intake_eq_demand
    (hdemand : ∀ i, (m i).demand = required)
    (htrim : ∀ i, Persists (m i) → required < (m i).intake →
      ∃ j, Persists (m j) ∧ (m j).intake < (m i).intake)
    (i : I) (hs : FloorSelection.Selected (fun j => Persists (m j))
      (fun j => (m j).intake) i) : (m i).intake = (m i).demand := by
  have hfloor : ∀ j, Persists (m j) → required ≤ (m j).intake := by
    intro j hj
    simpa only [Capacity, hdemand j] using capacity_necessary (m j) hj
  have h := FloorSelection.selected_eq_floor_of_surplus_undercut
    (fun j => Persists (m j)) (fun j => (m j).intake) required hfloor htrim i hs
  exact h.trans (hdemand i).symm

/-- Selection bounds the conserved reserve by its initial value. No finite-store hypothesis
is assumed; the substantive extra premise is a cheaper persisting option at every surplus. -/
theorem selected_reserve_bounded
    (hdemand : ∀ i, (m i).demand = required)
    (htrim : ∀ i, Persists (m i) → required < (m i).intake →
      ∃ j, Persists (m j) ∧ (m j).intake < (m i).intake)
    (i : I) (hs : FloorSelection.Selected (fun j => Persists (m j))
      (fun j => (m j).intake) i) :
    ∀ n, 0 ≤ ((m i).trace n).reserve ∧
      ((m i).trace n).reserve ≤ ((m i).trace 0).reserve := by
  have heq := selected_intake_eq_demand m required hdemand htrim i hs
  have hstep : ∀ n, ((m i).trace (n+1)).reserve = ((m i).trace n).reserve + 0 := by
    intro n
    rw [(m i).reserve_step, heq]
    ring
  intro n
  have hconstant := CapacityPartitioning.constant_drift_formula
    (fun n => ((m i).trace n).reserve) 0 hstep n
  simp only [mul_zero, add_zero] at hconstant
  exact ⟨(viable_at (m i) hs.1 n).1, le_of_eq hconstant⟩

/-- The existing billing bridge applies when its boundary debt is this selected reserve.
The inventory, primitive calibration, common clock and phase-coupled local recurrence remain
physical premises. In particular this theorem does not turn a capacity inequality into phase. -/
theorem operational_action_eq_phase
    (hdemand : ∀ i, (m i).demand = required)
    (htrim : ∀ i, Persists (m i) → required < (m i).intake →
      ∃ j, Persists (m j) ∧ (m j).intake < (m i).intake)
    (i : I) (hs : FloorSelection.Selected (fun j => Persists (m j))
      (fun j => (m j).intake) i)
    {Op Account : Type*} [Fintype Op] {period : ℕ}
    (B : OperationalBilling.Cycle Op Account period) {phase c : ℝ}
    (hp : 0 < period) (hc : ∀ op, B.price op = c)
    (q : ℕ → Fin (period+1) → ℝ)
    (hreserve : ∀ n, q n 0 = ((m i).trace (n*period)).reserve)
    (hstep : ∀ n t, q n t.succ = q n t.castSucc + phase - B.workAt t)
    (hlink : ∀ n, q (n+1) 0 = q n (Fin.last period)) :
    OperationalClock.demand c (Fintype.card Op) (1 / (period : ℝ)) = phase := by
  apply B.operational_action_eq_phase hp hc q hstep hlink
    (C := ((m i).trace 0).reserve)
  intro n
  rw [hreserve n]
  exact selected_reserve_bounded m required hdemand htrim i hs (n*period)

end PersistenceMechanics.ReserveSelection
