import E8Action.Measurement
import Mathlib

/-!
# The node's record reads branch weights

The node's record of a unitary transfer reads branch `j` with the Born weight of the row
(`branch_is_born`). The weights sum to one (`branch_weights_sum`). This is the amplitude-readout
part of the K2 receiver contract.

Open in K2: identify `RingReceiver`'s ports and requests with the pointer register; prove the
registration tolerance.
-/

noncomputable section
namespace ParticleSubstrate.NodeRecord
open Matrix E8Action.Measurement

/-- The Born weight of branch `j` in row `g` of a unitary transfer. -/
def branchWeight (U : Matrix (Fin 3) (Fin 3) ℂ) (g j : Fin 3) : ℝ :=
  Complex.normSq (U g j)

/-- **The branch weights of a row sum to one.** -/
theorem branch_weights_sum (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U * Uᴴ = 1) (g : Fin 3) :
    ∑ j, branchWeight U g j = 1 := by
  have h := congrFun (congrFun hU g) g
  have hR : ((∑ j, branchWeight U g j : ℝ) : ℂ) = 1 := by
    simpa [branchWeight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.mul_conj] using h
  exact_mod_cast hR

/-- **The record reads the Born weight of the row.** -/
theorem branch_is_born (U : Matrix (Fin 3) (Fin 3) ℂ) (g j : Fin 3) :
    normSq (pointerProj j (measure (prepare (fun k => U g k)))) = branchWeight U g j := by
  simpa [branchWeight] using born (N := 2) (fun k => U g k) j

/-- **Branch weights are nonnegative.** -/
theorem branch_weight_nonneg (U : Matrix (Fin 3) (Fin 3) ℂ) (g j : Fin 3) :
    0 ≤ branchWeight U g j :=
  Complex.normSq_nonneg (U g j)

end ParticleSubstrate.NodeRecord
