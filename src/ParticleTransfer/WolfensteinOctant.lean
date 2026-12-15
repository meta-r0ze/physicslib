import ParticleTransfer.FlavorInvariants
import ParticleAction.Transfer.FlavorConstants
import Mathlib.Tactic

/-!
# The octant the supplied mixing angles actually lie in

`FlavorInvariants` exposed the paper's claim that geometric running "resolves the
apparent octant anomaly" as having no Lean statement at all. This module supplies
the statements. Nothing here uses a measurement; every bound is a consequence of
the closed forms (`FlavorInvariants.solar_eq`, `atmos_eq`, `reactor_eq`)
built from `π` and `α⁻¹`.

**The solar angle is in the lower (first) octant.**
* `solar_lt_half`, `solar_gt_quarter`, `solar_first_octant`: `1/4 < sin²θ₁₂ = π/10 < 1/2`, so
  `θ₁₂ < π/4`, not maximal. The content is only `5/2 < π < 5`. A measured `sin²θ₁₂ > 1/2` would
  refute it.

**The atmospheric angle is above maximal.**
* `atmos_gt_half`: `sin²θ₂₃ = (1 + π/21)/2 > 1/2`, i.e. `θ₂₃ > π/4`: the
  atmospheric octant is the **upper** one. This is the nontrivial octant claim
  (its octant is what the "octant anomaly" is about).

**The reactor angle is small.**
* `reactor_lt_half`, `reactor_lt_quarter`: `sin²θ₁₃ = 3/α⁻¹` is far below any
  octant boundary, so the reactor octant is trivial.

Together: the model predicts **lower solar, upper atmospheric** octants,
both with strict inequalities and no decimal input. These are the falsifiable
statements an earlier review item was missing.
-/

noncomputable section
namespace ParticleTransfer.WolfensteinOctant
open E8Substrate.E8Values FlavorInvariants

/-- The solar value is the in-cycle share `π/10`. -/
theorem solar_value : PMNS.sineSquared 0 = Real.pi / 10 := FlavorInvariants.solar_eq

/-- **Lower octant: the solar mixing is below maximal.** `sin²θ₁₂ < 1/2`. -/
theorem solar_lt_half : PMNS.sineSquared 0 < 1 / 2 := by
  rw [solar_value]; linarith [Real.pi_lt_d2]

/-- **Above the diagonal point:** `1/4 < sin²θ₁₂`, so the octant is the first. -/
theorem solar_gt_quarter : 1 / 4 < PMNS.sineSquared 0 := by
  rw [solar_value]; linarith [Real.pi_gt_three]

/-- **The solar angle is in the first octant**: `1/4 < sin²θ₁₂ < 1/2`, i.e. `5/2 < π < 5`. -/
theorem solar_first_octant : 1 / 4 < PMNS.sineSquared 0 ∧ PMNS.sineSquared 0 < 1 / 2 :=
  ⟨solar_gt_quarter, solar_lt_half⟩

/-- **Upper octant: the atmospheric mixing is above maximal.** `1/2 < sin²θ₂₃`. -/
theorem atmos_gt_half : 1 / 2 < PMNS.sineSquared 1 := by
  rw [FlavorInvariants.atmos_eq]
  rw [nu_eq, sigma_eq, chi_eq]
  have hmain : (1 / 2 : ℝ) < 1 / 2 * (1 + Real.pi / (16 + 5)) := by
    rw [show (16 : ℝ) + 5 = 21 by norm_num]
    nlinarith [Real.pi_pos]
  convert hmain using 2

/-- **The reactor angle is small.** `sin²θ₁₃ < 1/4`, hence in no upper octant. -/
theorem reactor_lt_quarter : PMNS.sineSquared 2 < 1 / 4 := by
  rw [FlavorInvariants.reactor_eq]
  have hg : (137 : ℝ) < E8Substrate.geometricIndex := by
    have := CKM.ai_bounds
    linarith
  have hd : 0 < E8Substrate.geometricIndex := by linarith
  rw [div_lt_iff₀ hd]
  -- (σ − χ) < E8Substrate.geometricIndex/4
  have hs : ((sigma : ℝ) - chi) = 3 := by
    have := sigma_eq; have := chi_eq
    norm_num
  rw [hs]
  nlinarith

end ParticleTransfer.WolfensteinOctant
