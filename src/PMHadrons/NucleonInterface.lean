import PMHadrons.NucleonBase
import PMAction.Execution.CompositeExecution
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The nucleon as a composite: its binding holds its own lines

The nucleon holds the `Delta^2` events of the causal cone (`NucleonBase.causalCone_eq_sq`). In phase
per tick that is `Delta` (`nucleon_phase`: `massEvents Delta = Delta^2`, the electron's one event
being `1/Delta` per tick). Read the nucleon as a `PMAction.Execution.CompositeExecution` of three
parts whose interface overhead is that phase.

`nucleon_binding_capacity`: with one line per part (intake at most `pi` per tick), a persisting
nucleon's interface has capacity above `10 pi`: the binding holds more than ten lines of its own,
fourteen lines in all (`43 > 13 pi`). So the nucleon's mass is not its parts': it is the cells its
binding occupies, as `PMHadrons.Occupancy` and `NucleonBase` state (the occupancy, not the
constituent list, sets the mass).

Readings: the nucleon's overhead per tick is its cone (`hov`); each part has one line.
-/

noncomputable section
namespace PMHadrons.NucleonInterface
open PMSubstrate.E8Values PMSubstrate.OccupancyCost PMAction.Execution
open PersistenceMechanics.PillarNecessity

/-- The cone's `Delta^2` events are a phase of `Delta` per tick. -/
theorem nucleon_phase : massEvents (Delta : ℝ) = (NucleonBase.causalCone : ℝ) := by
  rw [massEvents_eq, NucleonBase.causalCone_eq_sq]
  push_cast
  ring

/-- **The nucleon's binding holds more than ten lines of its own.** -/
theorem nucleon_binding_capacity {E : Type*} [NormedAddCommGroup E] {P Q G : Type*}
    [ProtocolReading P] [ProtocolReading Q] (c : CompositeExecution E P Q 3 G) (hp : c.Persists)
    (hov : c.interface.overhead = Delta)
    (hin : ∀ i, (c.part i).model.intake ≤ Real.pi) (hd : ∀ i, 0 ≤ (c.part i).model.demand) :
    10 * Real.pi < c.interface.capacity := by
  have h := c.own_capacity_needed hp hin hd
  rw [hov, Delta_eq] at h
  push_cast at h
  linarith [Real.pi_lt_d2]

end PMHadrons.NucleonInterface
