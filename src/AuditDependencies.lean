import PersistenceMechanics
import PMSubstrate
import PMAction
import PMConstants
import PMKAutomaton
import PMElementaryParticles
import PMFermionConstants
import PMElementaryParticlesDecay
import PMFlavor
import PMHadrons
import PMHadronsDecay
import PMAtoms
import PMCosmology
import Classification
import Lean

/-! Top-level dependency audit: a paper must not import a later paper. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let anyPrefix (ps : List Name) (n : Name) : Bool := ps.any (fun p => p.isPrefixOf n)
  -- The native machine shares the PMAction build layer. Packet-level
  -- transport follows PMConstants.
  let machine (n : Name) : Bool := (`PMKAutomaton.Machine).isPrefixOf n
  let transport (n : Name) : Bool := (`PMKAutomaton).isPrefixOf n && !machine n
  -- Modules that make up the checked paper tree (the `src` libraries).
  let paperMod (n : Name) : Bool :=
    anyPrefix [`PersistenceMechanics, `PMSubstrate, `PMAction, `PMConstants, `PMKAutomaton, `PMFlavor,
      `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] n
  -- The `tools/e8p` value tool; it may import `src`, but `src` must not import it.
  let toolsMod (n : Name) : Bool :=
    anyPrefix [`E8PConstants, `E8PConstantsProof, `ConstantsMain] n
  let forbidden (mod dep : Name) : Bool :=
    if paperMod mod && toolsMod dep then
      true
    else if (`PMAction).isPrefixOf mod || machine mod then
      transport dep ||
        anyPrefix [`PMConstants, `PMFlavor, `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMConstants).isPrefixOf mod then
      transport dep ||
        anyPrefix [`PMFlavor, `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if transport mod then
      anyPrefix [`PMFlavor, `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMElementaryParticles).isPrefixOf mod then
      anyPrefix [`PMFermionConstants, `PMFlavor, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMFermionConstants).isPrefixOf mod then
      anyPrefix [`PMFlavor, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMElementaryParticlesDecay).isPrefixOf mod then
      anyPrefix [`PMFlavor, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMFlavor).isPrefixOf mod then
      anyPrefix [`PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMHadronsDecay).isPrefixOf mod then
      anyPrefix [`PMAtoms, `PMCosmology] dep
    else if (`PMHadrons).isPrefixOf mod then
      anyPrefix [`PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMAtoms).isPrefixOf mod then
      (`PMCosmology).isPrefixOf dep
    else if (`PMSubstrate).isPrefixOf mod then
      anyPrefix [`PMAction, `PMConstants, `PMKAutomaton, `PMFlavor, `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PersistenceMechanics).isPrefixOf mod then
      anyPrefix [`PMSubstrate, `PMAction, `PMConstants, `PMKAutomaton, `PMFlavor, `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`Classification).isPrefixOf mod || (`CN1).isPrefixOf mod || (`ELEM).isPrefixOf mod then
      anyPrefix [`PersistenceMechanics, `PMSubstrate, `PMAction, `PMConstants, `PMKAutomaton, `PMFlavor,
        `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else
      false
  let mut checked : Nat := 0
  for idx in List.range env.header.moduleData.size do
    let mod := env.header.modules[idx]!.module
    let data := env.header.moduleData[idx]!
    for imp in data.imports do
      checked := checked + 1
      if forbidden mod imp.module then
        if paperMod mod && toolsMod imp.module then
          throwError "Forbidden dependency: paper module {mod} imports the e8p tool module {imp.module} (src must stay free of tools/e8p)"
        else
          throwError "Forbidden dependency: {mod} imports {imp.module}"
  if checked == 0 then
    throwError "No imports found"
  logInfo m!"Top-level dependency audit passed: {checked} direct imports checked"
