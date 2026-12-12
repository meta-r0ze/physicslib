import PMKAutomaton.NodeAction
import PMAction.Execution.ModeRecord
import PMAction.ChiralityConvention
import Lean

open Matrix

example (r : Fin 2 → ℂ) :
    PMAction.Execution.ModeRecord.modeUpdate (PMAction.ConcreteFermion.hamiltonian 0 0)
      PMSubstrate.ClockScale.recordTick.electronUnits *ᵥ
      PMAction.ChiralityConvention.physicalBackground r =
      PMAction.ChiralityConvention.physicalBackground r :=
  PMAction.Execution.ModeRecord.stationary_fixed _ _
    (PMAction.ChiralityConvention.physicalBackground_kernel r) _

example : ¬ 0 < (0 : ℝ) * PMSubstrate.ClockScale.recordTick.electronUnits := by simp

#print axioms PMAction.Execution.ModeRecord.stationary_fixed
#print axioms PMAction.ChiralityConvention.physicalBackground_kernel
#print axioms PMKAutomaton.NodeAction.branch_phase_invariant

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if ["PMFlavor", "PMElementaryParticles", "PMFermionConstants",
        "PMHadronConstants", "PMHadrons", "PMAtoms", "PMCosmology"].any
        (fun p => mod.toString.startsWith p) then
      throwError "Later-library import: {mod}"
  logInfo "Node construction diagnostic: no later libraries imported"
