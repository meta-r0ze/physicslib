import PersistenceMechanics
import E8Substrate
import E8Action
import E8Constants
import E8Transitions
import E8Transfer
import ParticleSubstrate
import ParticleAction
import ParticleConstants
import ParticleTransitions
import ParticleTransfer
import HadronSubstrate
import HadronAction
import HadronConstants
import HadronTransitions
import HadronTransfer
import AtomSubstrate
import PMAtoms
import PMCosmology
import Classification
import Lean

/-! Top-level strict axiom audit: every project declaration may depend only on
`propext`, `Classical.choice` and `Quot.sound`.

The scope is the declarations loaded by these library roots and their imports,
not every file on disk. A theorem's explicit hypotheses and a model's definitions
are not extra axioms. This audit does not classify physical premises or numeral
provenance; that review is described in `tools/ai_lint.txt`. Dependencies must be
built from the source revision being audited. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let prefixes : List Name :=
    [`PersistenceMechanics, `E8Substrate, `E8Action, `E8Constants, `E8Transitions, `E8Transfer, `ParticleSubstrate,
     `ParticleTransfer, `ParticleAction, `ParticleConstants, `ParticleTransitions, `HadronSubstrate, `HadronAction, `HadronConstants, `HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology,
     `Classification, `CN1, `ELEM]
  let isProject (n : Name) : Bool := prefixes.any (fun p => p.isPrefixOf n)
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let fromProject := match env.getModuleIdxFor? name with
      | some idx => isProject env.allImportedModuleNames[idx.toNat]!
      | none => false
    if fromProject || isProject name then
      for dep in ← Lean.collectAxioms name do
        unless dep == ``propext || dep == ``Classical.choice || dep == ``Quot.sound do
          throwError "Unapproved axiom {dep} in {name}"
      checked := checked + 1
  if checked == 0 then
    throwError "No project declarations found"
  logInfo m!"Top-level strict axiom audit passed: {checked} declarations"
