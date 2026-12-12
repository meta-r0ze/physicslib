import PMKAutomaton.NodeAction
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := [``PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.stationary_pillars,
    ``PersistenceMechanics.Execution.CompositeExecution.WithStationaryParts.total_demand_le_capacity,
    ``PMKAutomaton.NodeLaws.reference_persists, ``PMKAutomaton.NodeLaws.reference_service_iff,
    ``PMKAutomaton.NodeLaws.withReference_persists, ``PMKAutomaton.NodeLaws.response,
    ``PMKAutomaton.NodeLaws.reference_response, ``PMKAutomaton.NodeLaws.hermitian_response,
    ``PMKAutomaton.NodeLaws.born_reference_column, ``PMKAutomaton.NodeLaws.born_rows, ``PMKAutomaton.NodeLaws.born_columns,
    ``PMKAutomaton.NodeLaws.ledger, ``PMKAutomaton.NodeLaws.service_gaps,
    ``PMKAutomaton.NodeLaws.service_successor, ``PMKAutomaton.NodeLaws.service_next_cycle,
    ``PMKAutomaton.NodeLaws.ring_lap_const, ``PMKAutomaton.NodeLaws.ring_source_neutral,
    ``PMKAutomaton.NodeAction.action_eq_work]
  for name in names do
    unless env.contains name do throwError "Missing declaration {name}"
    for dep in ← Lean.collectAxioms name do
      unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
        throwError "Unapproved axiom {dep} in {name}"
  for mod in env.allImportedModuleNames do
    if ["PMFlavor", "PMElementaryParticles", "PMFermionConstants", "PMHadronConstants",
        "PMHadrons", "PMAtoms", "PMCosmology"].any (fun p => mod.toString.startsWith p) then
      throwError "Later-library import {mod}"
  logInfo m!"Node laws: {names.length} declarations use only standard axioms; no later imports"
