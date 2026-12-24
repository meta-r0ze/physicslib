import E8Substrate.Impedance
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# What the universe is made of: counts and their readings

The counts are exact. Reading them as amounts of matter is a premise (SCOPE, Cosmology).

* `darkRatio`: `248/48 = 31/6`, all E8 directions per active label. `dark_count_check`: leaving the active
  labels out gives `25/6` instead.
* `omegaRatio_bounds`: the corrected count, `5.3775–5.3776`.
* `equality_redshift`: matter overtakes light at `1 + z = ρ_m/ρ_r`. The value `1075π` is assigned.
-/

noncomputable section
namespace PMCosmology.Composition

def darkRatio : ℝ := 248/48

theorem darkRatio_eq : darkRatio = 31/6 := by norm_num [darkRatio]

/-- If the active modes are part of the total, the inactive/active count is one less. -/
theorem dark_count_check : ((248 : ℝ)-48)/48 = 25/6 ∧ darkRatio = 1+25/6 := by
  norm_num [darkRatio]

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

/-- Supplied pressureless-matter and radiation dilution, in terms of redshift. -/
def matter (ρm z : ℝ) : ℝ := ρm*(1+z)^3
def radiation (ρr z : ℝ) : ℝ := ρr*(1+z)^4

/-- Equality is at 1+z=ρm₀/ρr₀, not z=ρm₀/ρr₀. -/
theorem equality_redshift (ρm ρr z : ℝ) (hr : 0 < ρr) (hz : -1 < z) :
    matter ρm z = radiation ρr z ↔ z = ρm/ρr-1 := by
  have hn : (1+z)^3 ≠ 0 := pow_ne_zero _ (by linarith)
  have he : matter ρm z = radiation ρr z ↔ ρm = ρr*(1+z) := by
    unfold matter radiation
    rw [pow_succ]
    constructor
    · intro h
      apply mul_right_cancel₀ hn
      nlinarith only [h]
    · intro h
      rw [h]
      ring
  rw [he]
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- Assigned multiplier 1075. The proposed geometric equality redshift requires a density-amplitude
ratio; the geometric product alone does not derive that ratio. -/
theorem geometric_equality_requires_ratio (ρm ρr : ℝ) (hr : 0 < ρr) :
    matter ρm (1075*Real.pi) = radiation ρr (1075*Real.pi) ↔
      ρm/ρr = 1+1075*Real.pi := by
  rw [equality_redshift ρm ρr _ hr (by have := Real.pi_pos; linarith)]
  constructor <;> intro h <;> linarith

/-- With darkRatio units of cold dark matter per baryon unit, baryons supply
6/37 of baryon-plus-cold-dark-matter density. -/
theorem baryon_fraction_of_cold_matter (b : ℝ) (hb : 0 < b) :
    b / (b + darkRatio * b) = 6 / 37 := by
  rw [darkRatio_eq]
  field_simp [show b + 31 / 6 * b ≠ 0 by positivity]
  ring

/-- At equality, when these two matter components balance radiation, baryons
supply 3/37 of the combined matter and radiation density. -/
theorem baryon_fraction_at_equality (b r : ℝ) (hb : 0 < b)
    (heq : b + darkRatio * b = r) :
    b / (b + darkRatio * b + r) = 3 / 37 := by
  rw [← heq, darkRatio_eq]
  apply (div_eq_iff (by positivity)).2
  ring

/-- Assigned multiplier 1075. The proposed geometric equality redshift `z_eq = 1075π`, with a rational enclosure. -/
theorem z_eq_bounds : (3377.2121 : ℝ) < 1075*Real.pi ∧ 1075*Real.pi < 3377.2122 := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  constructor <;> nlinarith

end PMCosmology.Composition
