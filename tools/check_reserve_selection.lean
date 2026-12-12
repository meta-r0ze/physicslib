import PersistenceMechanics.ReserveSelection
import Lean

/-! Targeted standard-axiom / foundation-boundary check; not a whole-tree audit. -/
#print axioms PersistenceMechanics.FloorSelection.selected_eq_floor_of_surplus_undercut
#print axioms PersistenceMechanics.ReserveSelection.finite_reserve_balances
#print axioms PersistenceMechanics.ReserveSelection.selected_intake_eq_demand
#print axioms PersistenceMechanics.ReserveSelection.selected_reserve_bounded
#print axioms PersistenceMechanics.ReserveSelection.operational_action_eq_phase

-- A discrete supply can be selected strictly above its necessary demand floor.
example : PersistenceMechanics.FloorSelection.Selected
    (fun n : ℕ => 3 ≤ 2*n) (fun n => (n : ℝ)) 2 ∧ (3/2 : ℝ) < 2 := by
  refine ⟨⟨by decide, ?_⟩, by norm_num⟩
  intro n hn
  have h : 2 ≤ n := by omega
  change (2 : ℝ) ≤ (n : ℝ)
  exact_mod_cast h

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod.toString.startsWith "PM" then
      throwError "Substrate/application import in generic selection: {mod}"
  for name in [``PersistenceMechanics.FloorSelection.selected_eq_floor_of_surplus_undercut,
      ``PersistenceMechanics.ReserveSelection.finite_reserve_balances,
      ``PersistenceMechanics.ReserveSelection.selected_intake_eq_demand,
      ``PersistenceMechanics.ReserveSelection.selected_reserve_bounded,
      ``PersistenceMechanics.ReserveSelection.operational_action_eq_phase] do
    for dep in ← Lean.collectAxioms name do
      unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
        throwError "Unapproved axiom {dep} in {name}"
  logInfo "Selection: five declarations use only standard axioms; no downstream imports"
