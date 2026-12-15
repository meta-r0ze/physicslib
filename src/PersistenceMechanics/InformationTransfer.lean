import PersistenceMechanics.EffectiveAction
import Mathlib.Tactic

/-!

# Three information-transfer modes

Paper V's transfer classification (PM-5-InfoTransfer `2_ie_dynamics.tex`), stated
substrate-generally. That the three exhaust the stable transfers is a conjecture.

```
Boundary Conduction : adjacent, continuous, interface-limited
Capacity Promotion  : hierarchical, expands the capacity bound
Coordinate Jump     : non-adjacent, discontinuous, address-space leap
```

A transfer channel carries a phase and a cost; its amplitude and rate use the
same effective-action form as every other PM process.

On E8 (E8Transfer, ParticleAction `NodeBoundary`, ParticleTransfer) conduction is the in-cycle
route, promotion the route through the reference wall, and jump the other-wall route.
-/

noncomputable section
namespace PersistenceMechanics.InformationTransfer

open PersistenceMechanics.EffectiveAction

inductive TransferMode
  | conduction
  | promotion
  | jump
  deriving DecidableEq, Repr

def TransferMode.adjacent : TransferMode → Bool
  | .conduction => true
  | .promotion => true
  | .jump => false

def TransferMode.continuous : TransferMode → Bool
  | .conduction => true
  | .promotion => false
  | .jump => false

def TransferMode.expandsCapacity : TransferMode → Bool
  | .conduction => false
  | .promotion => true
  | .jump => false

theorem modes_pairwise_distinct :
    TransferMode.conduction ≠ .promotion ∧
    TransferMode.conduction ≠ .jump ∧
    TransferMode.promotion ≠ .jump := by
  decide

/-- A transfer channel: phase action, cost, required capacity, margin. -/
structure TransferChannel where
  mode : TransferMode
  phase : ℝ
  cost : ℝ
  capacityRequired : ℝ
  margin : ℝ

/-- Transfer amplitude from the shared effective-action form. -/
def TransferChannel.amplitude (β : ℝ) (c : TransferChannel) : ℂ :=
  EffectiveAction.amplitude c.phase β c.cost

/-- Transfer rate. -/
def TransferChannel.rate (β : ℝ) (c : TransferChannel) : ℝ :=
  c.margin * Complex.normSq (c.amplitude β)

/-- A transfer is admissible when capacity suffices. -/
def TransferChannel.admissible (available : ℝ) (c : TransferChannel) : Prop :=
  c.capacityRequired ≤ available

/-- Boundary conduction is interface-limited: it cannot expand capacity. -/
theorem conduction_not_expanding :
    TransferMode.conduction.expandsCapacity = false := rfl

/-- Capacity promotion is the only mode that expands the capacity bound. -/
theorem promotion_expands :
    TransferMode.promotion.expandsCapacity = true := rfl

end PersistenceMechanics.InformationTransfer
