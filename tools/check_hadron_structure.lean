import HadronAction.NucleonInterface
import HadronConstants.MesonLines
import HadronConstants.NucleonLedger

open PersistenceMechanics.Execution PersistenceMechanics.PillarNecessity

-- Multi-line budgets depend on total admitted lines, not semantic part count.
example {E P Q G : Type*} [NormedAddCommGroup E] {n : ℕ}
    (c : CompositeExecution E P Q n G) (k : Fin n → ℕ)
    (hin : ∀ i, (c.part i).model.intake ≤ (k i : ℝ) * Real.pi)
    (hd : ∀ i, 0 ≤ (c.part i).model.demand) :
    c.slack ≤ (∑ i, (k i : ℝ)) * Real.pi := by
  simpa only [Finset.sum_mul] using c.slack_le_budgets (fun i => (k i : ℝ) * Real.pi) hin hd

-- The corrected pi0 allocation conserves the existing mass budget.
example : 2 * HadronConstants.MesonLines.pion0Beta + HadronConstants.MesonLines.pion0Overhead =
    HadronConstants.CompositeMasses.pion0 / (E8Substrate.E8Values.Delta : ℝ) :=
  HadronConstants.MesonLines.pion0_phase_partition

-- Canonical spin count preserves the proposed nucleon and Delta values.
example : HadronConstants.NucleonLedger.spinOccupation 1 =
    (9 / 2 : ℝ) * HadronSubstrate.Units.line := by
  simpa [HadronSubstrate.Units.line] using HadronConstants.NucleonLedger.nucleon_spin_occupation

example : HadronConstants.NucleonLedger.spinOccupation 3 =
    (9 : ℝ) * HadronSubstrate.Units.line := by
  simpa [HadronSubstrate.Units.line] using HadronConstants.NucleonLedger.delta_spin_occupation

open Lean Elab Command in
run_cmd do
  if (← getEnv).contains `E8Action.PairSubRecord.alignedPairs then
    throwError "retired duplicate alignment definition remains in the import closure"

#print axioms PersistenceMechanics.Execution.CompositeExecution.total_demand_le_capacity
#print axioms PersistenceMechanics.Execution.CompositeExecution.slack_le_budgets
#print axioms PersistenceMechanics.Execution.CompositeExecution.own_capacity_needed_budgets
#print axioms HadronAction.NucleonInterface.nucleon_phase_partition
#print axioms HadronAction.NucleonInterface.nucleon_persists
#print axioms HadronConstants.MesonLines.pion0_phase_partition
#print axioms HadronConstants.CompositeTemplate.open_cells
#print axioms HadronConstants.NucleonBase.row_eq_cost
#print axioms HadronConstants.NucleonLedger.neutron_minus_proton_systems
#print axioms HadronConstants.NucleonLedger.deltaLedger_eq
