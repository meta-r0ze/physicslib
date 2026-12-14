import ParticleAction.PassageAction
import ParticleFlavor.Wolfenstein
import ParticleFlavor.PromotionPath
import ParticleFlavor.VubSeriesPath

/-! The two crossing coefficients in terms of independent basis probes.
These flags are for the separate factors, not consecutive resets of a
propagating state. -/
noncomputable section
namespace ParticleFlavor.QuarkAction
open ParticleAction.PassageAction E8Action.CommonResponse CKM ComplexConjugate

theorem crossing_flags (u : ℂ) (hu : u * conj u = 1) :
    let f := stateFlag (rot13 c13 s13 u) (Pi.single 0 1)
    let g := stateFlag (rot23 c23 s23) (Pi.single 1 1)
    s13^2 = 4*f*(1-f) ∧ vcb^2 = c13^2 * (4*g*(1-g)) := by
  dsimp only
  rw [basis_flag _ (rot13_one_reference Wolfenstein.c13_pyth hu).1,
      basis_flag _ (rot23_one_reference Wolfenstein.c23_pyth).1]
  change s13^2 = 4*((1-c13)/2)*(1-(1-c13)/2) ∧
    vcb^2 = c13^2 * (4*((1-c23)/2)*(1-(1-c23)/2))
  constructor
  · linarith [Wolfenstein.c13_pyth]
  · have e : vcb = s23*c13 := (div_mul_cancel₀ vcb Wolfenstein.c13_pos.ne').symm
    rw [e, mul_pow, show s23^2 = 1-c23^2 by linarith [Wolfenstein.c23_pyth]]
    ring

/-- The reported promotion coefficient requires exactly unit aperture width
within the saved-leg ansatz. Incidence cannot supply this width. -/
theorem width_iff (w : ℝ) :
    PromotionPath.envelope w / (E8Substrate.geometricIndex -
      Real.pi * (E8Substrate.E8Values.D : ℝ)) = vcb ↔ w = 1 := by
  rw [PromotionPath.vcb_eq]
  have h : E8Substrate.geometricIndex - Real.pi * (E8Substrate.E8Values.D : ℝ) ≠ 0 := by
    rw [E8Substrate.E8Values.D_eq]
    push_cast
    linarith [ai_bounds.1, Real.pi_lt_d6]
  rw [div_left_inj' h]
  simp [PromotionPath.envelope, Real.pi_ne_zero]

/-- A different series boundary cannot give the same 13 coefficient. -/
theorem boundary_iff (b : ℝ) :
    1 / (2*E8Substrate.geometricIndex + b) = s13 ↔ b = Real.pi := by
  simp [s13, one_div]

end ParticleFlavor.QuarkAction
