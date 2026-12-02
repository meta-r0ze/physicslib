import PMAction.Generations
import PMAction.ClassAdmission
import PMAction.SectorObservation

/-! Vector-readout collisions and class-independent abstract Hamiltonian freedom. No native carrier-to-Dirac embedding is used. -/
noncomputable section
namespace PMConstants.GenerationVacuumChoice
open Matrix PMAction
theorem vector_readout_fails (c : Fin 3) :
    ¬ ∃ update : (Fin 4 → ℤ) → (Fin 4 → ℤ), ∀ v : CarrierCost.Packet c c,
      CarrierCost.packetVector (CarrierCost.firstWallRoot c v) =
        update (CarrierCost.packetVector v) :=
  CarrierCost.equal_class_vector_not_closed c

private theorem common_eigenvalue (k : Fin 3 → ℝ) (δ : ℝ) (energy : ℂ)
    (v : ConcreteFermion.Sites → ℂ)
    (hv : ConcreteFermion.hamiltonian k δ *ᵥ v = energy • v) (w : Fin 3 → ℂ) :
    ClassAdmission.observedGenerator k δ *ᵥ (fun q : ClassAdmission.Modes => w q.1 * v q.2) =
      energy • (fun q : ClassAdmission.Modes => w q.1 * v q.2) := by
  ext ⟨c, i⟩
  rw [ClassAdmission.observedGenerator, SectorObservation.action_fibre]
  change (ConcreteFermion.hamiltonian k δ *ᵥ (w c • v)) i = _
  rw [Matrix.mulVec_smul, hv]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem unbroken_class_freedom (k : Fin 3 → ℝ) (δ : ℝ) (energy : ℂ)
    (v : ConcreteFermion.Sites → ℂ)
    (hv : ConcreteFermion.hamiltonian k δ *ᵥ v = energy • v) (w : Fin 3 → ℂ) :
    ClassAdmission.observedGenerator k δ *ᵥ
        (fun q : ClassAdmission.Modes => w q.1 * v q.2) =
      energy • (fun q : ClassAdmission.Modes => w q.1 * v q.2) :=
  common_eigenvalue k δ energy v hv w

end PMConstants.GenerationVacuumChoice
