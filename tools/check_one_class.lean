import PMFlavor.CKM
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := [``PMKAutomaton.NodeLaws.one_class_node,
    ``PMKAutomaton.NodeLaws.class_exchange_split, ``PMKAutomaton.NodeLaws.robust_fixed_iff,
    ``PMFlavor.CKM.rot23_one_reference, ``PMFlavor.CKM.rot13_one_reference,
    ``PMFlavor.CKM.rot12_one_reference, ``PMFlavor.CKM.ckm_one_reference_product]
  for name in names do
    unless env.contains name do throwError "Missing {name}"
    for dep in ← Lean.collectAxioms name do
      unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
        throwError "Unapproved axiom {dep} in {name}"
  logInfo m!"One-reference laws: {names.length} declarations use only standard axioms"
