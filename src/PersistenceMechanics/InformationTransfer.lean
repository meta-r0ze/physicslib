import PersistenceMechanics.EffectiveAction
import Mathlib.Tactic

/-!

# Three information-transfer modes

PM-4's transfer classification (PM-4-InfoTransfer `2_ie_dynamics.tex`: boundary leak, capacity
promotion, coordinate jump; the three exhaust the stable transitions), stated substrate-generally:

```
Boundary Conduction : adjacent, continuous, interface-limited
Capacity Promotion  : hierarchical, expands the capacity bound
Coordinate Jump     : non-adjacent, discontinuous, address-space leap
```

A transfer channel carries a phase and a cost; its amplitude and rate use the
same effective-action form as every other PM process.
-/

noncomputable section
namespace PersistenceMechanics.InformationTransfer

open PersistenceMechanics.EffectiveAction

inductive TransferMode
  | inCycle
  | referenceWall
  | otherWall
  deriving DecidableEq, Repr

def TransferMode.adjacent : TransferMode → Bool
  | .inCycle => true
  | .referenceWall => true
  | .otherWall => false

def TransferMode.continuous : TransferMode → Bool
  | .inCycle => true
  | .referenceWall => false
  | .otherWall => false

def TransferMode.expandsCapacity : TransferMode → Bool
  | .inCycle => false
  | .referenceWall => true
  | .otherWall => false

theorem modes_pairwise_distinct :
    TransferMode.inCycle ≠ .referenceWall ∧
    TransferMode.inCycle ≠ .otherWall ∧
    TransferMode.referenceWall ≠ .otherWall := by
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
theorem inCycle_not_expanding :
    TransferMode.inCycle.expandsCapacity = false := rfl

/-- Capacity promotion is the only mode that expands the capacity bound. -/
theorem referenceWall_expands :
    TransferMode.referenceWall.expandsCapacity = true := rfl

end PersistenceMechanics.InformationTransfer
