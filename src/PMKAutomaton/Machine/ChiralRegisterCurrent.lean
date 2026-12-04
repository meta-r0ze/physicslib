import PMAction.WallChiralCurrent
import PMAction.TensorKernel
import PMAction.GaugeRecordEmbedding
import PMAction.ChiralityConvention

/-! Abstract chiral-current/reference facts on spacetime spin times an independent payload. Retired internal-axis register readouts are removed. -/
noncomputable section
namespace PMAction.ChiralRegisterCurrent
open Matrix PMAction ConcreteFermion WallChiralCurrent
open scoped Kronecker
variable {b : Type*} [Fintype b] [DecidableEq b]
def wallSelector : Matrix Sites Sites ℂ := fromBlocks 0 0 0 1

theorem wall_action (ψ : Sites → ℂ) : wallSelector *ᵥ ψ = secondWall ψ := by
  ext s
  cases s <;> simp [wallSelector, fromBlocks_mulVec, secondWall]

theorem action_on_zero (B : Matrix b b ℂ) (ψ : Sites × b → ℂ)
    (h : (hamiltonian 0 0 ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ = 0) :
    (projector ⊗ₖ B) *ᵥ ψ = (wallSelector ⊗ₖ B) *ᵥ ψ := by
  apply TensorKernel.agree_on_kernel (hamiltonian 0 0) projector wallSelector B _ ψ h
  intro v hv
  exact (kernel_projector v hv).trans (wall_action v).symm

theorem preserves_zero (B : Matrix b b ℂ) (ψ : Sites × b → ℂ)
    (h : (hamiltonian 0 0 ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ = 0) :
    (hamiltonian 0 0 ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ((projector ⊗ₖ B) *ᵥ ψ) = 0 :=
  TensorKernel.map_kernel _ _ B projected_zero_mode ψ h

def referenceInput (r : Fin 2 → ℂ) (w : b → ℂ) : Sites × b → ℂ :=
  fun q => ChiralityConvention.physicalBackground r q.1 * w q.2

omit [DecidableEq b] in
theorem reference_action (B : Matrix b b ℂ) (r : Fin 2 → ℂ) (w : b → ℂ) :
    (projector ⊗ₖ B) *ᵥ referenceInput r w = referenceInput r (B *ᵥ w) := by
  ext ⟨i,j⟩
  change ((projector ⊗ₖ B) *ᵥ
    (fun q : Sites × b => ChiralityConvention.physicalBackground r q.1 * w q.2)) (i,j) = _
  rw [GaugeRecordEmbedding.tensor_packet, ChiralityConvention.weak_acts_on_reference]
  rfl

end PMAction.ChiralRegisterCurrent
