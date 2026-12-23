import PMCosmology.Scaling
import E8Substrate.Impedance

/-! The corrected dark count. Anchor propagation lives in
`SubstrateLoad.response` and numerical comparisons in e8p. -/
noncomputable section
namespace PMCosmology.Tensions
open PMCosmology

/-- The corrected dark count `248/(3ν(1−χ/Δ+α))` with `α = 1/α⁻¹`. -/
def omegaRatio : ℝ := 248 / (48 * (1 - 2 / 43 + 1 / E8Substrate.geometricIndex))

/-- Certified enclosure `5.3775 < OmegaRatio < 5.3776`. -/
theorem omegaRatio_bounds : (5.3775 : ℝ) < omegaRatio ∧ omegaRatio < 5.3776 := by
  have hs : (137.0359992 : ℝ) < E8Substrate.geometricIndex ∧
      E8Substrate.geometricIndex < 137.0359993 := by
    have h := E8Substrate.geometricIndex_bounds; constructor <;> linarith [h.1, h.2]
  have hs0 : (0 : ℝ) < E8Substrate.geometricIndex := by linarith [hs.1]
  have hu : 1 / E8Substrate.geometricIndex < 1 / 137.0359992 :=
    one_div_lt_one_div_of_lt (by norm_num) hs.1
  have hl : 1 / 137.0359993 < 1 / E8Substrate.geometricIndex :=
    one_div_lt_one_div_of_lt hs0 hs.2
  have hx0 : (0 : ℝ) < 1 / E8Substrate.geometricIndex := by positivity
  have hD : (0 : ℝ) < 48 * (1 - 2 / 43 + 1 / E8Substrate.geometricIndex) := by nlinarith
  unfold omegaRatio
  constructor
  · rw [lt_div_iff₀ hD]
    nlinarith [hu, hl, hx0]
  · rw [div_lt_iff₀ hD]
    nlinarith [hu, hl, hx0]

end PMCosmology.Tensions
