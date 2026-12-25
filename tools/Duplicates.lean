import E8Transitions
import ParticleAction
import ParticleSubstrate
import ParticleConstants

/-!
Looks for duplicate work. Run it after a build: `lake env lean tools/Duplicates.lean`

1. Definitions of a vector of E8, or of a list of them, that have the same value (the order in a list does not count).
2. Theorems with the same statement, up to the names of bound variables.

It is a list to read, not a gate. A second name is right if it is a coordinate of a table, a value exported by a `Values` module, or a step in a proof.
Compare the list with the table "E8 objects and their one name" in `AGENTS.md`. It does not see two definitions of one idea that have different values.
-/

open Lean Meta

abbrev Vec := Fin 8 → ℤ

set_option maxHeartbeats 0

def vecKey (v : Vec) : ℕ := (List.finRange 8).foldl (fun s i => s * 101 + (v i + 50).toNat) 0
def listKey (l : List Vec) : ℕ := l.length * 10 ^ 30 + (l.map fun v => vecKey v ^ 2 % 1000000007).sum

def ours : List Name := [`PersistenceMechanics, `E8Substrate, `E8Action, `E8Constants, `E8Transitions, `E8Transfer, `ParticleSubstrate, `ParticleAction, `ParticleConstants]

def generated (n : Name) : Bool :=
  let s := n.toString
  ["match_", "._", ".eq_", ".inj", ".sizeOf"].any fun p => (s.splitOn p).length > 1

def report : MetaM Unit := do
  let env ← getEnv
  let mut values : Std.HashMap (Bool × Nat) (Array Name) := {}
  let mut statements : Std.HashMap Expr (Array Name) := {}
  for (n, c) in env.constants.toList do
    if n.isInternal || generated n then continue
    let some m := env.getModuleFor? n | continue
    if !ours.contains m.getRoot then continue
    match c with
    | .thmInfo _ => statements := statements.insert c.type ((statements.getD c.type #[]).push n)
    | .defnInfo _ =>
      if c.type.isSort || !c.levelParams.isEmpty then continue
      let isVec ← try isDefEq c.type (mkConst ``Vec) catch _ => pure false
      let isList ← if isVec then pure false else
        try isDefEq c.type (mkApp (mkConst ``List [0]) (mkConst ``Vec)) catch _ => pure false
      if !isVec && !isList then continue
      if let .ok (.lit (.natVal k)) := Kernel.whnf env {} (mkApp (mkConst (if isVec then ``vecKey else ``listKey)) (mkConst n)) then
        values := values.insert (isVec, k) ((values.getD (isVec, k) #[]).push n)
    | _ => pure ()
  for (_, v) in values.toList do
    if v.size > 1 then logInfo m!"same value: {v.toList}"
  for (_, v) in statements.toList do
    if v.size > 1 then logInfo m!"same statement: {v.toList}"

#eval report
