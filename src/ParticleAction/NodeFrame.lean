import ParticleAction.NodeDensity

/-! Passive label changes for the shared generation register. A frame lists
global indices in local order. Its zeroth index names the reference.
No physical operation or resource cost is assigned to this relabelling. -/
noncomputable section
namespace ParticleAction.NodeFrame
open Matrix

variable (f g : Equiv.Perm (Fin 3))

/-- Unique transport preserving the underlying vector. -/
def handoff (x : Fin 3 → ℂ) : Fin 3 → ℂ := x ∘ f.symm ∘ g

theorem transport (v : Fin 3 → ℂ) : handoff f g (v ∘ f) = v ∘ g := by
  funext i
  simp [handoff]

theorem unique (H : (Fin 3 → ℂ) → Fin 3 → ℂ)
    (h : ∀ v, H (v ∘ f) = v ∘ g) : H = handoff f g := by
  funext x
  simpa [handoff, Function.comp_def] using h (x ∘ f.symm)

/-- Keeping the same local reference value for every input is possible
exactly when the two global references agree. -/
theorem same_axis_iff : (∀ x, handoff f g x 0 = x 0) ↔ f 0 = g 0 := by
  constructor
  · intro h
    have e := h ((Pi.single (f 0) (1 : ℂ) : Fin 3 → ℂ) ∘ f)
    rw [transport] at e
    by_contra ne
    simp [Ne.symm ne] at e
  · intro e x
    simp [handoff, ← e]

def passage (U : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  (U *ᵥ (x ∘ f.symm)) ∘ f

theorem fixed (U : Matrix (Fin 3) (Fin 3) ℂ) (h : NodeLaws.OneClassNode U (f 0))
    (x : Fin 3 → ℂ) : passage f U x 0 = x 0 := by
  simpa [passage] using NodeDensity.reference_amplitude U (f 0) h (x ∘ f.symm)

theorem pair (U V : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    passage g V (handoff f g (passage f U (v ∘ f))) = ((V * U) *ᵥ v) ∘ g := by
  simp [passage, handoff, Function.comp_def, Matrix.mulVec_mulVec]

end ParticleAction.NodeFrame
