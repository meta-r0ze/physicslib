import ParticleAction.NodeRecord
import ParticleTransfer.CKM
import ParticleTransitions.MuonTransition

/-!
# The flavor event as an admitted transition

The flavor event is a transition between admitted label records (`flavorTransition_holds`). It
lands on one branch `j` per event with weight `|V_gj|²`, read by the node's record
(`ckm_branch_is_born`); the weights sum to one.

Open: identify each label state's `LightParams` with its ParticleAction catalogue mode (ParticleAction owns the catalogue);
the companion update of the in-cycle word (`ParticleAction.Transfer.InCycleEvent.selected_encode`).
-/

noncomputable section
namespace ParticleTransfer.FlavorTransition
open Matrix ComplexConjugate E8Action.Measurement
open ParticleSubstrate ParticleAction ParticleTransfer.CKM
open PersistenceMechanics PersistenceMechanics.Execution PersistenceMechanics.UnitaryPillars
open E8Action.Execution E8Action.Execution.MovingRecord

/-- **The flavor event**: one label record hands off at tick `n` to the next label record. -/
def flavorTransition (before after : LightParams) (n : ℕ) :
    TransitionExecution ℝ UnitaryProtocol 1 where
  before := before.record E8Substrate.ClockScale.recordTick.electronUnits
    E8Substrate.ClockScale.recordTick.positive
  products := fun _ => after.record E8Substrate.ClockScale.recordTick.electronUnits
    E8Substrate.ClockScale.recordTick.positive
  handoff := n
  carry := fun _ _ => (after.record E8Substrate.ClockScale.recordTick.electronUnits
    E8Substrate.ClockScale.recordTick.positive).start
  carry_start := fun _ => rfl

/-- **The flavor event holds**: the `before` record is viable until tick `n`, and the product
record is within one line. -/
theorem flavorTransition_holds (before after : LightParams) (n : ℕ)
    (hb : (before.record E8Substrate.ClockScale.recordTick.electronUnits
      E8Substrate.ClockScale.recordTick.positive).ViableUntil n)
    (hp : lightEnergy after.ε after.m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    (flavorTransition before after n).Holds :=
  ⟨hb, fun _ => RestExecution.restExecution_persists _
    (movingProtocol_coherent after.ε after.m _ after.hε _ _ after.hm)
    _ _ (ModeRecord.single_line_iff.mpr hp)⟩

/-- The CKM matrix as a unitary transfer. -/
def ckmMatrix (c12 s12 c23 s23 c13 s13 : ℝ) (u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (ParticleTransfer.CKM.ckm c12 s12 c23 s23 c13 s13 u)

/-- **The CKM branch weights of a row sum to one.** -/
theorem ckm_branch_weights_sum {c12 s12 c23 s23 c13 s13 : ℝ} {u : ℂ}
    (r12 : c12^2 + s12^2 = 1) (r23 : c23^2 + s23^2 = 1) (r13 : c13^2 + s13^2 = 1)
    (hu : u * conj u = 1) (g : Fin 3) :
    ∑ j, NodeRecord.branchWeight (ckmMatrix c12 s12 c23 s23 c13 s13 u) g j = 1 := by
  apply NodeRecord.branch_weights_sum
  exact mul_eq_one_comm.mp (ParticleTransfer.CKM.ckm_product_unitary r12 r23 r13 hu)

/-- **The node's record reads the CKM branch weight.** -/
theorem ckm_branch_is_born (c12 s12 c23 s23 c13 s13 : ℝ) (u : ℂ) (g j : Fin 3) :
    normSq (pointerProj j (measure (prepare
      (fun k => ckmMatrix c12 s12 c23 s23 c13 s13 u g k)))) =
      NodeRecord.branchWeight (ckmMatrix c12 s12 c23 s23 c13 s13 u) g j :=
  NodeRecord.branch_is_born (ckmMatrix c12 s12 c23 s23 c13 s13 u) g j

end ParticleTransfer.FlavorTransition
