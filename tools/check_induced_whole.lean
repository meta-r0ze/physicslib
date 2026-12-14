import PersistenceMechanics.Execution.InducedWhole
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let own := match env.getModuleIdxFor? name with
      | some idx => env.allImportedModuleNames[idx.toNat]! == `PersistenceMechanics.Execution.InducedWhole
      | none => false
    if own then
      for dep in ← Lean.collectAxioms name do
        unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
          throwError "Unapproved axiom {dep} in {name}"
      checked := checked + 1
  if checked == 0 then throwError "No induced-whole declarations checked"
  for mod in env.allImportedModuleNames do
    if ["E8", "Particle", "Hadron", "PMAtoms", "PMCosmology"].any (fun p => mod.toString.startsWith p) then
      throwError "Substrate/application dependency {mod}"
  logInfo m!"Induced whole: {checked} declarations use only standard axioms; substrate-independent"
