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

/-! Top-level dependency audit.

Three groups. **Foundation**: PersistenceMechanics, E8Substrate, E8Action (with
`E8Action.Machine`), E8Constants, E8Transitions, E8Transfer, strictly in that order; it imports nothing
from the later groups. **Particles**: ParticleSubstrate transport, ParticleAction, ParticleConstants,
ParticleTransitions, ParticleTransfer. They read the Foundation and each other. The default
direction is that order; an import against it (a back-edge) must be listed in `backEdges` below.
**Composites**: HadronSubstrate, HadronAction, HadronConstants, HadronTransitions, HadronTransfer, AtomSubstrate, PMAtoms, PMCosmology, strictly in
that order, reading everything above. Lean already forbids module cycles. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let anyPrefix (ps : List Name) (n : Name) : Bool := ps.any (fun p => p.isPrefixOf n)
  -- Particles-group imports against the default direction, as `(module, imported module)`.
  -- Each is also listed in the importing library's OVERVIEW.
  let backEdges : List (Name × Name) := []
  -- Packet-level transport is in the Particles group. The node machine is
  -- part of the E8Action Foundation library.
  let transport (n : Name) : Bool := (`ParticleSubstrate).isPrefixOf n
  let composites : List Name := [`HadronSubstrate, `HadronAction, `HadronConstants, `HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology]
  -- Particles-group rank in the default direction (transport first).
  let particleRank (n : Name) : Option Nat :=
    if transport n then some 0
    else if (`ParticleTransitions).isPrefixOf n then some 3
    else if (`ParticleAction).isPrefixOf n then some 1
    else if (`ParticleConstants).isPrefixOf n then some 2
    else if (`ParticleTransfer).isPrefixOf n then some 4
    else none
  let particle (n : Name) : Bool := (particleRank n).isSome
  -- Modules that make up the checked paper tree (the `src` libraries).
  let paperMod (n : Name) : Bool :=
    anyPrefix [`PersistenceMechanics, `E8Substrate, `E8Action, `E8Constants, `E8Transitions, `E8Transfer, `ParticleSubstrate, `ParticleTransfer,
      `ParticleAction, `ParticleConstants, `ParticleTransitions, `HadronSubstrate, `HadronAction, `HadronConstants, `HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology] n
  -- The `tools/e8p` value tool; it may import `src`, but `src` must not import it.
  let toolsMod (n : Name) : Bool :=
    anyPrefix [`E8PConstants, `E8PConstantsProof, `ConstantsMain] n
  let later (n : Name) : Bool := particle n || anyPrefix composites n
  let forbidden (mod dep : Name) : Bool :=
    if paperMod mod && toolsMod dep then
      true
    else if (`PersistenceMechanics).isPrefixOf mod then
      anyPrefix [`E8Substrate, `E8Action, `E8Constants, `E8Transitions, `E8Transfer, `ParticleSubstrate] dep || later dep
    else if (`E8Substrate).isPrefixOf mod then
      anyPrefix [`E8Action, `E8Constants, `E8Transitions, `E8Transfer, `ParticleSubstrate] dep || later dep
    else if (`E8Action).isPrefixOf mod then
      anyPrefix [`E8Constants, `E8Transitions, `E8Transfer] dep || later dep
    else if (`E8Constants).isPrefixOf mod then
      anyPrefix [`E8Transitions, `E8Transfer] dep || later dep
    else if (`E8Transitions).isPrefixOf mod then
      (`E8Transfer).isPrefixOf dep || later dep
    else if (`E8Transfer).isPrefixOf mod then
      later dep
    else if particle mod then
      if anyPrefix composites dep then true
      else match particleRank mod, particleRank dep with
        | some r, some s => decide (s > r) && !(backEdges.contains (mod, dep))
        | _, _ => false
    else if (`HadronSubstrate).isPrefixOf mod then
      anyPrefix [`HadronAction, `HadronConstants, `HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology] dep
    else if (`HadronAction).isPrefixOf mod then
      anyPrefix [`HadronConstants, `HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology] dep
    else if (`HadronConstants).isPrefixOf mod then
      anyPrefix [`HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology] dep
    else if (`HadronTransitions).isPrefixOf mod then
      anyPrefix [`HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology] dep
    else if (`HadronTransfer).isPrefixOf mod then
      anyPrefix [`AtomSubstrate, `PMAtoms, `PMCosmology] dep
    else if (`AtomSubstrate).isPrefixOf mod then
      anyPrefix [`PMAtoms, `PMCosmology] dep
    else if (`PMAtoms).isPrefixOf mod then
      (`PMCosmology).isPrefixOf dep
    else if (`Classification).isPrefixOf mod || (`CN1).isPrefixOf mod || (`ELEM).isPrefixOf mod then
      anyPrefix [`PersistenceMechanics, `E8Substrate, `E8Action, `E8Constants, `E8Transitions, `E8Transfer, `ParticleSubstrate, `ParticleTransfer,
        `ParticleAction, `ParticleConstants, `ParticleTransitions, `HadronSubstrate, `HadronAction, `HadronConstants, `HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology] dep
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
