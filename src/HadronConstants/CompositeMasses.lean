import ParticleAction.SharedUnits
import E8Constants.Values
import E8Substrate.PillarValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!

# Composite masses: the occupancy cost of a persistent carrier cohort

**Status: proposed ledgers (`M`).** The formulas below are the paper's proposed ledgers. Their values
match data; no term is derived from the composite yet (TODO, Masses). They are comparison records for
downstream use (`Values`), not tests of other results.

The mass of an E8 composite is what its persistent configuration costs on the
substrate. Masses are in `m_e` unless stated. Every numeral is the canonical
`E8Substrate.E8Values` invariant (`D = 4`, `Δ = 43`, `ν = 16`, `σ = 5`, `χ = 2`,
`R_M = 172`, `N = 32`, `L_embed = 31`), so no bare literal remains. `α⁻¹` is the
derived six-pillar cell budget (`geometricIndex`), `α = 1/α⁻¹`.

The Toll and Margin entering these ledgers are the canonical pillar terms
`E8Substrate.tollTerm baseline` and `E8Substrate.marginTerm baseline`; they are the exact values
`167/14090240` and `1/343914` (`E8Substrate.tollTerm_val`, `E8Substrate.marginTerm_val`). The nucleons share the pillar base
`Δ² − πD − 1/D`:

| Formula | Value | Comparison |
| --- | --- | --- |
| `m_p = base + σ·Toll − Margin/χ − α(D + 1/D)` | `1836.15267344` | CODATA `1836.152673426(32)`: `proton_ratio` within `0.6σ` |
| `m_n = base + σ/2 + (σ−χ)·Toll − Margin` | `1838.68366203` | CODATA `1838.68366200(74)`: `neutron_ratio` within `0.1σ` |
| `m_π⁰ = 2α⁻¹ − χσ + 1/(ν − χ)` | `134.97701` MeV | PDG `134.9768(5)`: `pion_mass` within `0.9σ` |
| `m_π⁺ = 2α⁻¹ − χσ + 1/(ν − χ) + σ + D − α(σ−χ)/χ` | `139.57041` MeV | PDG `139.57039(18)`: `pion_plus_mev` within `0.1σ` |
| `m_K⁰ = (σ+χ)α⁻¹ − σ + Dσ − χπ/(ν − χ)` | `497.6124` MeV | PDG `497.611(13)`: `kaon0_mass` within `0.2σ` |
| `m_K⁺ = (σ+χ)α⁻¹ − σ + Dπ − 1/√2 − α(σ−χ)/χ` | `493.6762` MeV | PDG `493.677(16)`: `kaonPlus_mass` within `0.1σ` |
| `r_p = D ħ/(m_p c)` | `0.841236` fm | CODATA 2022 `0.84075(64)`: `proton_radius` within `0.8σ` |

Standard-Model names above are **comparison labels** for the E8 composites; the
right-hand column is the comparison (CODATA/PDG), the formula is the derived E8
occupancy cost. `m_e c² = 0.51099895069` MeV and `ħc = 197.3269804` MeV·fm
(CODATA 2022); their uncertainties are far below the comparisons. These certify
the stated formulas' values. They do not derive the formulas: each term's
assignment (which dimensions a composite synchronizes, the charge-load factors)
is the paper's proposed ledger (`M`). The cell form of the mesons is in `MesonMasses`, the
template + rest form in `HadronForm`, and the `e8p` pulls in `tools/e8p/E8PConstants/HadronConstants/CompositeMassPulls.lean`.
-/

noncomputable section
namespace HadronConstants.CompositeMasses
open ParticleAction
open E8Substrate
open E8Substrate.E8Values
export ParticleAction.SharedUnits (me hbarc pi_b a_b g_b)

/-- The pillar base `Δ² − πD − 1/D` shared by the nucleons. -/
def base : ℝ := (Delta : ℝ) ^ 2 - Real.pi * (D : ℝ) - 1 / (D : ℝ)

/-- Proton: base minus the pillar costs `σ·Toll`, `Margin/χ`, `α(D + 1/D)`. -/
def proton : ℝ := base + (sigma : ℝ) * E8Substrate.tollTerm E8Substrate.baseline -
  E8Substrate.marginTerm E8Substrate.baseline / (chi : ℝ) -
    E8Constants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ))

/-- Neutron: proton's base with the `σ/2` symmetry share and `(σ−χ)·Toll`. -/
def neutron : ℝ := base + (sigma : ℝ) / 2 +
  ((sigma : ℝ) - (chi : ℝ)) * E8Substrate.tollTerm E8Substrate.baseline -
    E8Substrate.marginTerm E8Substrate.baseline

def pion0 : ℝ := 2 * E8Substrate.geometricIndex - (chi : ℝ) * (sigma : ℝ) + 1 / ((nu : ℝ) - (chi : ℝ))

def pionPlus : ℝ := 2 * E8Substrate.geometricIndex - (chi : ℝ) * (sigma : ℝ) +
  1 / ((nu : ℝ) - (chi : ℝ)) + (sigma : ℝ) + (D : ℝ) -
    E8Constants.Values.alpha * (((sigma : ℝ) - (chi : ℝ)) / (chi : ℝ))

def kaon0 : ℝ := ((sigma : ℝ) + (chi : ℝ)) * E8Substrate.geometricIndex - (sigma : ℝ) + (D : ℝ) * (sigma : ℝ) -
  (chi : ℝ) * Real.pi / ((nu : ℝ) - (chi : ℝ))

def kaonPlus : ℝ := ((sigma : ℝ) + (chi : ℝ)) * E8Substrate.geometricIndex - (sigma : ℝ) + (D : ℝ) * Real.pi -
  1 / Real.sqrt 2 - E8Constants.Values.alpha * (((sigma : ℝ) - (chi : ℝ)) / (chi : ℝ))

theorem pion0_pos : 0 < pion0 := by
  unfold pion0
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq]
  have hg := g_b
  linarith

theorem kaon0_pos : 0 < kaon0 := by
  unfold kaon0
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.D_eq]
  have hg := g_b; have hp := pi_b
  linarith

theorem kaonPlus_pos : 0 < kaonPlus := by
  unfold kaonPlus
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.D_eq]
  have hg := g_b; have hp := pi_b; have ha := a_b
  have hs : (0.7071067811 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 0.7071067812 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    constructor
    · rw [lt_div_iff₀ hpos]; nlinarith
    · rw [div_lt_iff₀ hpos]; nlinarith
  nlinarith [hg.1, hp.1, ha.1, hs.1]

theorem proton_value : 1836.152673444 < proton ∧ proton < 1836.152673445 := by
  have hp := pi_b; have ha := a_b
  unfold proton base
  rw [E8Substrate.tollTerm_val, E8Substrate.marginTerm_val, E8Substrate.E8Values.Delta_eq, E8Substrate.E8Values.D_eq,
    E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  constructor <;> nlinarith [hp.1, hp.2, ha.1, ha.2]

theorem neutron_value : 1838.6836620 < neutron ∧ neutron < 1838.6836621 := by
  have hp := pi_b
  unfold neutron base
  rw [E8Substrate.tollTerm_val, E8Substrate.marginTerm_val, E8Substrate.E8Values.Delta_eq, E8Substrate.E8Values.D_eq,
    E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  constructor <;> nlinarith [hp.1, hp.2]

theorem kaonPlus_value : (966 : ℝ) < kaonPlus ∧ kaonPlus < (967 : ℝ) := by
  have hg := g_b; have hp := pi_b; have ha := a_b
  have hs : (0.7071067811 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 0.7071067812 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    constructor
    · rw [lt_div_iff₀ hpos]; nlinarith
    · rw [div_lt_iff₀ hpos]; nlinarith
  unfold kaonPlus
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2, hs.1, hs.2, ha.1, ha.2]

/-- Direct two-sided enclosure of the neutral pion in `m_e` units. -/
theorem pion0_value : (264.1 : ℝ) < pion0 ∧ pion0 < (264.2 : ℝ) := by
  have hg := g_b; have ha := a_b
  unfold pion0
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq]
  constructor <;> nlinarith [hg.1, hg.2, ha.1, ha.2]

def protonWith (k j : ℕ) : ℝ := base + k * E8Substrate.tollTerm E8Substrate.baseline -
  E8Substrate.marginTerm E8Substrate.baseline / j -
    E8Constants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ))
def neutronWith (k j : ℕ) : ℝ := base + (sigma : ℝ) / 2 +
  k * E8Substrate.tollTerm E8Substrate.baseline - E8Substrate.marginTerm E8Substrate.baseline / j

/-! ## Masses in MeV and the proton radius (`m_e`, `ħc` as unit inputs)

Direct enclosures of the E8 values, so the comparison layer does not have to read them off a
pull against the measurement. -/

/-- E8 neutral pion in MeV: `134.97701…`. -/
theorem pion0_mev_value : (134.977014 : ℝ) < pion0 * me ∧ pion0 * me < 134.977015 := by
  have hg := g_b
  unfold pion0 me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq]
  constructor <;> nlinarith [hg.1, hg.2]

/-- The charged pion in `m_e` units. -/
theorem pionPlus_value : (273.1 : ℝ) < pionPlus ∧ pionPlus < 273.2 := by
  have hg := g_b; have ha := a_b
  unfold pionPlus
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, ha.1, ha.2]

/-- E8 charged pion in MeV: `139.5704112…`. -/
theorem pionPlus_mev_value : (139.570411 : ℝ) < pionPlus * me ∧ pionPlus * me < 139.570412 := by
  have hg := g_b; have ha := a_b
  unfold pionPlus me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, ha.1, ha.2]

/-- E8 neutral kaon in MeV: `497.61241…`. -/
theorem kaon0_mev_value : (497.612411 : ℝ) < kaon0 * me ∧ kaon0 * me < 497.612412 := by
  have hg := g_b; have hp := pi_b
  unfold kaon0 me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.D_eq,
    E8Substrate.E8Values.nu_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2]

/-- E8 charged kaon in MeV: `493.67624…`. -/
theorem kaonPlus_mev_value :
    (493.676245 : ℝ) < kaonPlus * me ∧ kaonPlus * me < 493.676246 := by
  have hg := g_b; have hp := pi_b; have ha := a_b
  have hs : (0.7071067811 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 0.7071067812 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    constructor
    · rw [lt_div_iff₀ hpos]; nlinarith
    · rw [div_lt_iff₀ hpos]; nlinarith
  unfold kaonPlus me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.D_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2, hs.1, hs.2, ha.1, ha.2]

/-- E8 proton charge radius `4ħ/(m_p c)` in fm: `0.84123564…`. [Reading: this is the charge
radius of the whole dressed proton, the three-carrier core and its charged pion cloud, about its
centre of mass. `HadronTransitions.PionCloud` uses it to fix the carrier cube's spacing,
`a = 0.692` fm (`tools/carrier_pion_cloud.py`).] -/
theorem protonRadius_value :
    (0.8412356 : ℝ) < 4 * hbarc / (proton * me) ∧ 4 * hbarc / (proton * me) < 0.8412357 := by
  have h := proton_value
  have hpos : 0 < proton * me := by unfold me E8Substrate.SIUnits.electronMassMeV; nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; unfold hbarc E8Substrate.SIUnits.hbarcMeVFm me E8Substrate.SIUnits.electronMassMeV; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold hbarc E8Substrate.SIUnits.hbarcMeVFm me E8Substrate.SIUnits.electronMassMeV; nlinarith

end HadronConstants.CompositeMasses

namespace HadronConstants
open E8Substrate.E8Values

/-- Proposed strange-part step over the light part, `σ/2` cells (`(σ/2)α⁻¹`). A proposed mass
account, not a substrate count; shared by `HadronTemplate`, `SpinFlip` and `MagneticShare`. Its
coefficient and allocation are not derived (HadronConstants TODO). -/
def strangeStep : ℝ := (sigma : ℝ) / 2 * E8Substrate.geometricIndex

end HadronConstants
