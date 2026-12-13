import HadronsSubstrate.NucleonInterface
import HadronsSubstrate.MesonLines
import HadronsSubstrate.NucleonLedger

open PersistenceMechanics.Execution PersistenceMechanics.PillarNecessity

-- Multi-line budgets depend on total admitted lines, not semantic part count.
example {E P Q G : Type*} [NormedAddCommGroup E] {n : ℕ}
    (c : CompositeExecution E P Q n G) (k : Fin n → ℕ)
    (hin : ∀ i, (c.part i).model.intake ≤ (k i : ℝ) * Real.pi)
    (hd : ∀ i, 0 ≤ (c.part i).model.demand) :
    c.slack ≤ (∑ i, (k i : ℝ)) * Real.pi := by
  simpa only [Finset.sum_mul] using c.slack_le_budgets (fun i => (k i : ℝ) * Real.pi) hin hd

-- The corrected pi0 allocation conserves the existing mass budget.
example : 2 * HadronsSubstrate.MesonLines.pion0Beta + HadronsSubstrate.MesonLines.pion0Overhead =
    HadronsSubstrate.CompositeMasses.pion0 / (E8Substrate.E8Values.Delta : ℝ) :=
  HadronsSubstrate.MesonLines.pion0_phase_partition

-- Canonical spin count preserves the proposed nucleon and Delta values.
example : HadronsSubstrate.NucleonLedger.spinOccupation 1 =
    (9 / 2 : ℝ) * HadronConstants.Units.line := by
  simpa [HadronConstants.Units.line] using HadronsSubstrate.NucleonLedger.nucleon_spin_occupation

example : HadronsSubstrate.NucleonLedger.spinOccupation 3 =
    (9 : ℝ) * HadronConstants.Units.line := by
  simpa [HadronConstants.Units.line] using HadronsSubstrate.NucleonLedger.delta_spin_occupation

open Lean Elab Command in
run_cmd do
  if (← getEnv).contains `E8Action.PairSubRecord.alignedPairs then
    throwError "retired duplicate alignment definition remains in the import closure"

#print axioms PersistenceMechanics.Execution.CompositeExecution.total_demand_le_capacity
#print axioms PersistenceMechanics.Execution.CompositeExecution.slack_le_budgets
#print axioms PersistenceMechanics.Execution.CompositeExecution.own_capacity_needed_budgets
#print axioms HadronsSubstrate.NucleonInterface.nucleon_phase_partition
#print axioms HadronsSubstrate.NucleonInterface.nucleon_persists
#print axioms HadronsSubstrate.MesonLines.pion0_phase_partition
#print axioms HadronsSubstrate.NucleonLedger.deltaLedger_eq
