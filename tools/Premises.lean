import PersistenceMechanics
import E8Substrate
import E8Action
import E8Constants
import E8Transitions
import E8Transfer
import ParticleSubstrate
import ParticleAction
import ParticleConstants
import ParticleTransfer
import ParticleTransitions
import HadronSubstrate
import HadronAction
import HadronConstants
import HadronTransitions
import HadronTransfer
import AtomSubstrate
import PMAtoms
import PMCosmology
import Lean

/-!
Can the premises be met? Run it after a build: `lake env lean tools/Premises.lean`. `./build.sh audit` runs it.

A theorem that takes a premise that nothing meets says nothing, and Lean does not object. So for each structure
of ours that holds a proof (a bundle of premises) this looks for an example: a definition or theorem that gives
one, or a proof that builds one, and does not take the same bundle. It fails if there is none.

It does not see a premise that is a plain hypothesis and not a structure. It does not say if an example is the one
that is meant, only that the bundle is not empty.
-/

open Lean Meta Elab Command

namespace PremiseCheck

def ours : List Name := [`PersistenceMechanics, `E8Substrate, `E8Action, `E8Constants, `E8Transitions, `E8Transfer, `ParticleSubstrate, `ParticleAction, `ParticleConstants, `ParticleTransfer, `ParticleTransitions, `HadronSubstrate, `HadronAction, `HadronConstants, `HadronTransitions, `HadronTransfer, `AtomSubstrate, `PMAtoms, `PMCosmology]

/-- Bundles that are empty on purpose, with the reason. -/
def allowed : List (Name × String) := []

/-- What a type asks for, and what it gives. -/
partial def split : Expr → List Expr → List Expr × Expr
  | .forallE _ t b _, acc => split b (t :: acc)
  | .mdata _ e, acc => split e acc
  | e, acc => (acc, e)

/-- Names that Lean makes for each structure. -/
def generated (n : Name) : Bool :=
  (n.isInternal && !isPrivateName n) || (n.components.any fun k => k == `mk || k == `_flat_ctor) ||
  match n with
  | .str _ t => ["casesOn", "rec", "recOn", "noConfusion", "noConfusionType", "below", "brecOn", "injEq", "inj", "ext", "ext_iff"].contains t
  | _ => false

run_cmd do
  let env ← getEnv
  let mine := env.header.moduleNames.map fun m => ours.contains m.getRoot
  let mut consts : Array (Name × ConstantInfo) := #[]
  for (n, c) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if mine[i.toNat]! then consts := consts.push (n, c)
  let mut bundles : NameSet := {}
  for (n, c) in consts do
    if let .inductInfo v := c then
      if isStructure env n then
        let mut holds := (split v.type []).2.isProp
        unless holds do
          for f in getStructureFields env n do
            let some p := getProjFnForField? env n f | continue
            let some ci := env.find? p | continue
            if ← liftTermElabM (forallTelescope ci.type fun _ b => do try Meta.isProp b catch _ => pure false) then holds := true
        if holds then bundles := bundles.insert n
  let mut users : NameMap Nat := {}
  let mut met : NameSet := {}
  for (n, c) in consts do
    if generated n then continue
    let inType := c.type.getUsedConstants.filter bundles.contains
    let built := match c.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.filterMap fun k => match k with
        | Name.str p "mk" => if bundles.contains p then some p else none
        | _ => none
      | none => #[]
    if inType.isEmpty && built.isEmpty then continue
    let (asks, gives) := split c.type []
    let mut taken : NameSet := {}
    for h in asks do
      for k in h.getUsedConstants do
        if bundles.contains k then taken := taken.insert k
    if c matches .thmInfo _ then
      for p in taken.toList do users := users.insert p ((users.find? p).getD 0 + 1)
    unless gives.isAppOf ``Not do
      for p in gives.getUsedConstants do
        if bundles.contains p && !taken.contains p then met := met.insert p
    for p in built do
      unless taken.contains p do met := met.insert p
  let count (p : Name) := (users.find? p).getD 0
  let empty := bundles.toList.filter fun p => !met.contains p && !(allowed.any (·.1 == p))
  let top := ((bundles.toList.map fun p => (count p, p)).toArray.qsort fun a b => a.1 > b.1).toList.take 12
  logInfo m!"Premise bundles: {bundles.toList.length}. The ones that most theorems take: {top.map fun (k, p) => s!"{p} ({k})"}"
  unless empty.isEmpty do
    throwError "No example for these bundles, so their theorems may say nothing: {empty.map fun p => s!"{p} ({count p} theorems)"}. Give one next to the definition."
  logInfo "Premise check passed"

end PremiseCheck
