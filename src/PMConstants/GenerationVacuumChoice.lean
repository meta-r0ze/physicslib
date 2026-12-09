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

private theorem common_eigenvalue_line (v : Fin 3 → ℝ) (δ : ℝ) (energy : ℂ)
    (psi : ConcreteFermion.Sites → ℂ)
    (hv : ConcreteFermion.lineHamiltonian v δ *ᵥ psi = energy • psi) (w : Fin 3 → ℂ) :
    ClassAdmission.observedGenerator_line v δ *ᵥ
        (fun q : ClassAdmission.Modes => w q.1 * psi q.2) =
      energy • (fun q : ClassAdmission.Modes => w q.1 * psi q.2) := by
  ext ⟨c, i⟩
  rw [ClassAdmission.observedGenerator_line, SectorObservation.action_fibre]
  change (ConcreteFermion.lineHamiltonian v δ *ᵥ (w c • psi)) i = _
  rw [Matrix.mulVec_smul, hv]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem common_eigenvalue (k : Fin 3 → ℝ) (δ : ℝ) (energy : ℂ)
    (v : ConcreteFermion.Sites → ℂ)
    (hv : ConcreteFermion.hamiltonian k δ *ᵥ v = energy • v) (w : Fin 3 → ℂ) :
    ClassAdmission.observedGenerator k δ *ᵥ (fun q : ClassAdmission.Modes => w q.1 * v q.2) =
      energy • (fun q : ClassAdmission.Modes => w q.1 * v q.2) := by
  rw [ClassAdmission.observedGenerator_eq_line]
  exact common_eigenvalue_line (fun j => Real.sin (k j)) δ energy v
    (by simpa [ConcreteFermion.hamiltonian_eq_line] using hv) w

theorem unbroken_class_freedom (k : Fin 3 → ℝ) (δ : ℝ) (energy : ℂ)
    (v : ConcreteFermion.Sites → ℂ)
    (hv : ConcreteFermion.hamiltonian k δ *ᵥ v = energy • v) (w : Fin 3 → ℂ) :
    ClassAdmission.observedGenerator k δ *ᵥ
        (fun q : ClassAdmission.Modes => w q.1 * v q.2) =
      energy • (fun q : ClassAdmission.Modes => w q.1 * v q.2) :=
  common_eigenvalue k δ energy v hv w

theorem unbroken_class_freedom_line (v : Fin 3 → ℝ) (δ : ℝ) (energy : ℂ)
    (psi : ConcreteFermion.Sites → ℂ)
    (hv : ConcreteFermion.lineHamiltonian v δ *ᵥ psi = energy • psi) (w : Fin 3 → ℂ) :
    ClassAdmission.observedGenerator_line v δ *ᵥ
        (fun q : ClassAdmission.Modes => w q.1 * psi q.2) =
      energy • (fun q : ClassAdmission.Modes => w q.1 * psi q.2) :=
  common_eigenvalue_line v δ energy psi hv w

end PMConstants.GenerationVacuumChoice
