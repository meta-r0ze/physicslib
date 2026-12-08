import PMFermionConstants.TopReserve
import PMConstants.WZOnShell

/-!
# The t row's custodial term in the W and Z masses

The W and Z masses obey the tree relation divided by `1 − Δr` (PMConstants `WZOnShell`), with
`Δr = Δα − (c²/s²) Δρ + remainder`. The leptonic `Δα` comes from the lepton rows
(`LeptonScreening`). The top part of `Δρ` is the t row's one-loop custodial term,
`Δρ_t = 3 G_F m_t² / (8 √2 π²)` (`deltaRho`), read with the E8 inputs, as `LeptonScreening` reads
the screening with the E8 rows.

* `deltaRho_budget`: with `G_F = 1/(√2 v²)` (`ElectroweakE8.fermi`) and `m_t = y v/√2` the VEV
  cancels: `Δρ_t = 3 y²/(32 π²)` for any `v ≠ 0`.
* `deltaRhoE8_eq`: the t row's `y² = 169/172` (`TopReserve.top_amplitude_sq`) gives
  `Δρ_t = 507/(5504 π²)`; `deltaRhoE8_bounds`: `0.00933 .. 0.00934`.
* `custodialShift`: its share of `Δr`, `(c²/s²) Δρ_t` with `s² = clockRatio`; about `0.0325`.

The hadronic `Δα` and the remainder (vertex, box, Higgs, subleading top) are open (PMConstants TODO).
-/

noncomputable section
namespace PMFermionConstants.TopScreening
open PMConstants.ElectroweakE8

/-- The one-loop custodial term of a heavy colour row of mass `m` with Fermi coupling `G`. -/
def deltaRho (G m : ℝ) : ℝ := 3 * G * m ^ 2 / (8 * Real.sqrt 2 * Real.pi ^ 2)

/-- `G m² = y²/(2√2)` with `G = 1/(√2 v²)` and `m = y v/√2`. -/
theorem fermi_mass_sq (v y : ℝ) (hv : v ≠ 0) :
    1 / (Real.sqrt 2 * v ^ 2) * (y * v / Real.sqrt 2) ^ 2 = y ^ 2 / (2 * Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_pow, mul_pow, h2]
  field_simp
  ring

/-- **The VEV cancels**: with `G = 1/(√2 v²)` and `m = y v/√2`, `Δρ = 3 y²/(32 π²)`. -/
theorem deltaRho_budget (v y : ℝ) (hv : v ≠ 0) :
    deltaRho (1 / (Real.sqrt 2 * v ^ 2)) (y * v / Real.sqrt 2) = 3 * y ^ 2 / (32 * Real.pi ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : 2 * Real.sqrt 2 * (8 * Real.sqrt 2 * Real.pi ^ 2) = 32 * Real.pi ^ 2 := by
    rw [show 2 * Real.sqrt 2 * (8 * Real.sqrt 2 * Real.pi ^ 2) =
      16 * Real.sqrt 2 ^ 2 * Real.pi ^ 2 by ring, h2]
    ring
  unfold deltaRho
  rw [show 3 * (1 / (Real.sqrt 2 * v ^ 2)) * (y * v / Real.sqrt 2) ^ 2 =
    3 * (1 / (Real.sqrt 2 * v ^ 2) * (y * v / Real.sqrt 2) ^ 2) by ring, fermi_mass_sq v y hv]
  rw [show 3 * (y ^ 2 / (2 * Real.sqrt 2)) / (8 * Real.sqrt 2 * Real.pi ^ 2) =
    3 * y ^ 2 / (2 * Real.sqrt 2 * (8 * Real.sqrt 2 * Real.pi ^ 2)) by field_simp, hd]

/-- The E8 value: the t row's transmitted amplitude `13/√172`. -/
def deltaRhoE8 : ℝ := 3 * (13 / Real.sqrt 172) ^ 2 / (32 * Real.pi ^ 2)

theorem deltaRhoE8_eq : deltaRhoE8 = 507 / (5504 * Real.pi ^ 2) := by
  unfold deltaRhoE8
  rw [TopReserve.top_amplitude_sq]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem deltaRhoE8_bounds : 0.00933 < deltaRhoE8 ∧ deltaRhoE8 < 0.00934 := by
  rw [deltaRhoE8_eq]
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6
  have hp : 0 < Real.pi ^ 2 := by positivity
  have hl : (9.8695 : ℝ) < Real.pi ^ 2 := by nlinarith [h1, h2]
  have hu : Real.pi ^ 2 < 9.8697 := by nlinarith [h1, h2]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- The custodial share of `Δr`: `(c²/s²) Δρ_t`, `s² = clockRatio`. -/
def custodialShift : ℝ := (1 - PMConstants.clockRatio) / PMConstants.clockRatio * deltaRhoE8

end PMFermionConstants.TopScreening
