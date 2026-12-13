import ParticleSubstrate.NodeAction
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := [``PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.stationary_pillars,
    ``PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.total_demand_le_capacity,
    ``ParticleSubstrate.NodeLaws.reference_persists, ``ParticleSubstrate.NodeLaws.reference_service_iff,
    ``ParticleSubstrate.NodeLaws.withReference_persists, ``ParticleSubstrate.NodeLaws.response,
    ``ParticleSubstrate.NodeLaws.reference_response, ``ParticleSubstrate.NodeLaws.hermitian_response,
    ``ParticleSubstrate.NodeLaws.born_reference_column, ``ParticleSubstrate.NodeLaws.born_rows, ``ParticleSubstrate.NodeLaws.born_columns,
    ``ParticleSubstrate.NodeLaws.ledger, ``ParticleSubstrate.NodeLaws.service_gaps,
    ``ParticleSubstrate.NodeLaws.service_successor, ``ParticleSubstrate.NodeLaws.service_next_cycle,
    ``ParticleSubstrate.NodeAction.action_eq_work]
  for name in names do
    unless env.contains name do throwError "Missing declaration {name}"
    for dep in ← Lean.collectAxioms name do
      unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
        throwError "Unapproved axiom {dep} in {name}"
  for mod in env.allImportedModuleNames do
    if ["PMFlavor", "ParticleAction", "ParticleConstants", "PMHadronConstants",
        "PMHadrons", "PMAtoms", "PMCosmology"].any (fun p => mod.toString.startsWith p) then
      throwError "Later-library import {mod}"
  logInfo m!"Node laws: {names.length} declarations use only standard axioms; no later imports"
