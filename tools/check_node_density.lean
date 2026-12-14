import ParticleAction.NodeAction
import Lean

/-! Targeted declaration/closure audit; does not build the whole project. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ownModules := [`ParticleAction.DensityGrain, `ParticleAction.NodeDensity]
  let extraNames := [`ParticleAction.NodeAction.density_work_by_owner,
    `PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.JointState,
    `PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.jointStart,
    `PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.jointTick]
  -- Read the owning modules' name tables, not every imported constant body.
  let mut names := extraNames.toArray
  for idx in [:env.header.modules.size] do
    let mod := env.header.modules[idx]!.module
    let data := env.header.moduleData[idx]!
    if ownModules.contains mod then
      names := names ++ data.constNames
    else if mod == `PersistenceMechanics.Execution.StationaryParts then
      names := names ++ data.constNames.filter
        ((`PersistenceMechanics.Execution.StationaryRealization).isPrefixOf ·)
  let mut checked : Nat := 0
  for name in names do
    unless (env.find? name).isSome do throwError "Missing audited declaration {name}"
    for dep in ← Lean.collectAxioms name do
      unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
        throwError "Unapproved axiom {dep} in {name}"
    checked := checked + 1
  if checked == 0 then throwError "No density-node declarations checked"
  for mod in env.allImportedModuleNames do
    if ["ParticleFlavor", "ParticleTransitions", "ParticleConstants", "Hadron", "PMAtoms",
        "PMCosmology"].any (fun p => mod.toString.startsWith p) then
      throwError "Later-library dependency {mod}"
  logInfo m!"Density node: {checked} new declarations use only standard axioms; no later-library imports"
