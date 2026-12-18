import Mathlib.Tactic

/-!
# A locked channel takes no transfer

A channel is locked when no step of the evolution changes its amplitude: it is reserved capacity,
not a dynamical partner. If a unitary step on two channels keeps the second channel's amplitude
for every input, the step moves no amplitude between the two channels in either direction
(`locked_channel_decouples`). So a link from a dynamical channel to a locked one carries nothing at
first order: the locked channel gives its partner no transfer amplitude and no first-order energy.

Substrate-independent. Application: the sterile channel `ν_R` (E8Constants
`ReferenceLink.sterile_singlet`, ParticleConstants TODO "Neutrino rows").
-/

namespace PersistenceMechanics.LockedChannel
open Matrix

/-- **A locked channel decouples.** A unitary step that never changes channel `1`'s amplitude has
no entry between channels `0` and `1`. -/
theorem locked_channel_decouples (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (hlock : ∀ ψ : Fin 2 → ℂ, (U *ᵥ ψ) 1 = ψ 1) : U 0 1 = 0 ∧ U 1 0 = 0 := by
  have h10 : U 1 0 = 0 := by
    have h := hlock (Pi.single 0 1)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have h11 : U 1 1 = 1 := by
    have h := hlock (Pi.single 1 1)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hn := congrFun (congrFun hU 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h11,
    Matrix.one_apply_eq, star_one, mul_one] at hn
  have h01 : U 0 1 = 0 := by simpa using hn
  exact ⟨h01, h10⟩

end PersistenceMechanics.LockedChannel
