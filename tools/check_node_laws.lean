import ParticleAction.NodeAction
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := [``PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.stationary_pillars,
    ``PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.total_demand_le_capacity,
    ``ParticleAction.NodeLaws.reference_persists, ``ParticleAction.NodeLaws.reference_service_iff,
    ``ParticleAction.NodeLaws.withReference_persists, ``ParticleAction.NodeLaws.response,
    ``ParticleAction.NodeLaws.reference_response, ``ParticleAction.NodeLaws.hermitian_response,
    ``ParticleAction.NodeLaws.born_reference_column, ``ParticleAction.NodeLaws.born_rows, ``ParticleAction.NodeLaws.born_columns,
    ``ParticleAction.NodeLaws.ledger, ``ParticleAction.NodeLaws.service_gaps,
    ``ParticleAction.NodeLaws.service_successor, ``ParticleAction.NodeLaws.service_next_cycle,
    ``ParticleAction.NodeAction.action_eq_work]
  for name in names do
    unless env.contains name do throwError "Missing declaration {name}"
    for dep in ← Lean.collectAxioms name do
      unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
        throwError "Unapproved axiom {dep} in {name}"
  for mod in env.allImportedModuleNames do
    if ["ParticleFlavor", "ParticleAction", "ParticleConstants", "HadronConstants",
        "HadronSubstrate", "PMAtoms", "PMCosmology"].any (fun p => mod.toString.startsWith p) then
      throwError "Later-library import {mod}"
  logInfo m!"Node laws: {names.length} declarations use only standard axioms; no later imports"
