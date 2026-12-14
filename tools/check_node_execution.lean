import ParticleAction.NodeAction
import E8Action.Execution.ModeRecord
import E8Action.ChiralityConvention
import Lean

open Matrix

example (r : Fin 2 → ℂ) :
    E8Action.Execution.ModeRecord.modeUpdate (E8Action.ConcreteFermion.hamiltonian 0 0)
      E8Substrate.ClockScale.recordTick.electronUnits *ᵥ
      E8Action.ChiralityConvention.physicalBackground r =
      E8Action.ChiralityConvention.physicalBackground r :=
  E8Action.Execution.ModeRecord.stationary_fixed _ _
    (E8Action.ChiralityConvention.physicalBackground_kernel r) _

example : ¬ 0 < (0 : ℝ) * E8Substrate.ClockScale.recordTick.electronUnits := by simp

#print axioms E8Action.Execution.ModeRecord.stationary_fixed
#print axioms E8Action.ChiralityConvention.physicalBackground_kernel
#print axioms ParticleAction.NodeAction.branch_phase_invariant

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if ["ParticleFlavor", "ParticleAction", "ParticleConstants",
        "HadronConstants", "HadronSubstrate", "PMAtoms", "PMCosmology"].any
        (fun p => mod.toString.startsWith p) then
      throwError "Later-library import: {mod}"
  logInfo "Node construction diagnostic: no later libraries imported"
