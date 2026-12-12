import PersistenceMechanics
import PMSubstrate
import PMAction
import PMConstants
import PMKAutomaton
import PMElementaryParticles
import PMFermionConstants
import PMElementaryParticlesDecay
import PMFlavor
import PMHadronConstants
import PMHadrons
import PMHadronsDecay
import PMAtoms
import PMCosmology
import Classification
import Lean

/-! Top-level dependency audit.

Three groups. **Foundation**: PersistenceMechanics, PMSubstrate, PMAction (with
`PMKAutomaton.Machine`), PMConstants, strictly in that order; it imports nothing from the later
groups. **Particles**: PMKAutomaton transport, PMElementaryParticles, PMFermionConstants,
PMElementaryParticlesDecay, PMFlavor. They read the Foundation and each other. The default
direction is that order; an import against it (a back-edge) must be listed in `backEdges` below.
**Composites**: PMHadronConstants, PMHadrons, PMHadronsDecay, PMAtoms, PMCosmology, strictly in
that order, reading everything above. Lean already forbids module cycles. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let anyPrefix (ps : List Name) (n : Name) : Bool := ps.any (fun p => p.isPrefixOf n)
  -- Particles-group imports against the default direction, as `(module, imported module)`.
  -- Each is also listed in the importing library's OVERVIEW.
  let backEdges : List (Name × Name) := []
  -- The native machine shares the PMAction build layer. Packet-level
  -- transport is in the Particles group.
  let machine (n : Name) : Bool := (`PMKAutomaton.Machine).isPrefixOf n
  let transport (n : Name) : Bool := (`PMKAutomaton).isPrefixOf n && !machine n
  let composites : List Name := [`PMHadronConstants, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology]
  -- Particles-group rank in the default direction (transport first).
  let particleRank (n : Name) : Option Nat :=
    if transport n then some 0
    else if (`PMElementaryParticlesDecay).isPrefixOf n then some 3
    else if (`PMElementaryParticles).isPrefixOf n then some 1
    else if (`PMFermionConstants).isPrefixOf n then some 2
    else if (`PMFlavor).isPrefixOf n then some 4
    else none
  let particle (n : Name) : Bool := (particleRank n).isSome
  -- Modules that make up the checked paper tree (the `src` libraries).
  let paperMod (n : Name) : Bool :=
    anyPrefix [`PersistenceMechanics, `PMSubstrate, `PMAction, `PMConstants, `PMKAutomaton, `PMFlavor,
      `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadronConstants, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] n
  -- The `tools/e8p` value tool; it may import `src`, but `src` must not import it.
  let toolsMod (n : Name) : Bool :=
    anyPrefix [`E8PConstants, `E8PConstantsProof, `ConstantsMain] n
  let later (n : Name) : Bool := particle n || anyPrefix composites n
  let forbidden (mod dep : Name) : Bool :=
    if paperMod mod && toolsMod dep then
      true
    else if (`PersistenceMechanics).isPrefixOf mod then
      anyPrefix [`PMSubstrate, `PMAction, `PMConstants, `PMKAutomaton] dep || later dep
    else if (`PMSubstrate).isPrefixOf mod then
      anyPrefix [`PMAction, `PMConstants, `PMKAutomaton] dep || later dep
    else if (`PMAction).isPrefixOf mod || machine mod then
      (`PMConstants).isPrefixOf dep || later dep
    else if (`PMConstants).isPrefixOf mod then
      later dep
    else if particle mod then
      if anyPrefix composites dep then true
      else match particleRank mod, particleRank dep with
        | some r, some s => decide (s > r) && !(backEdges.contains (mod, dep))
        | _, _ => false
    else if (`PMHadronConstants).isPrefixOf mod then
      anyPrefix [`PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMHadronsDecay).isPrefixOf mod then
      anyPrefix [`PMAtoms, `PMCosmology] dep
    else if (`PMHadrons).isPrefixOf mod then
      anyPrefix [`PMHadronsDecay, `PMAtoms, `PMCosmology] dep
    else if (`PMAtoms).isPrefixOf mod then
      (`PMCosmology).isPrefixOf dep
    else if (`Classification).isPrefixOf mod || (`CN1).isPrefixOf mod || (`ELEM).isPrefixOf mod then
      anyPrefix [`PersistenceMechanics, `PMSubstrate, `PMAction, `PMConstants, `PMKAutomaton, `PMFlavor,
        `PMElementaryParticles, `PMFermionConstants, `PMElementaryParticlesDecay, `PMHadronConstants, `PMHadrons, `PMHadronsDecay, `PMAtoms, `PMCosmology] dep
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
          throwError "Forbidden dependency: {mod} imports {imp.module} (a Particles back-edge must be listed in backEdges)"
  if checked == 0 then
    throwError "No imports found"
  logInfo m!"Top-level dependency audit passed: {checked} direct imports checked"
