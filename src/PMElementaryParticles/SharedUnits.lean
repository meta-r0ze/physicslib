import PMConstants.Values
import PMSubstrate.SIUnits
import PMSubstrate.Impedance
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shared units and couplings

Constants used at every particle level (leptons, quarks, hadrons): the electron mass and `ħc`
unit inputs (CODATA 2022), Paper I's `α` and `α⁻¹` with their certified bounds, and `G_F` in
`m_e⁻²`. Split out of `PMHadrons.CompositeMasses` and `PMHadrons.NeutronRate` so the
elementary-particle level does not import the hadron level; those modules re-export them.
-/

noncomputable section
namespace PMElementaryParticles.SharedUnits
open PMSubstrate PMConstants


/-- Electron mass in MeV (`PMSubstrate.SIUnits`, CODATA 2022). -/
def me : ℝ := PMSubstrate.SIUnits.electronMassMeV
/-- Electron mass in atomic mass units (`PMSubstrate.SIUnits`, CODATA 2022). -/
def electronMassU : ℚ := PMSubstrate.SIUnits.electronMassU
/-- `ħc` in MeV·fm (`PMSubstrate.SIUnits`). -/
def hbarc : ℝ := PMSubstrate.SIUnits.hbarcMeVFm

lemma pi_b : (3.14159265358979323846 : ℝ) < Real.pi ∧ Real.pi < 3.14159265358979323847 :=
  ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
lemma a_b : (0.007297352562 : ℝ) < PMConstants.Values.alpha ∧ PMConstants.Values.alpha < 0.007297352563 :=
  PMConstants.Values.alpha_bounds
lemma g_b : (137.035999212381397211 : ℝ) < PMSubstrate.geometricIndex ∧ PMSubstrate.geometricIndex < 137.035999212381397213 :=
  geometricIndex_bounds

theorem fermiME_pos : 0 < (PMConstants.Values.fermi 1) := by
  have h := Values.fermi_bounds
  have he : 0 < Values.electronGeV ^ 2 := by
    unfold Values.electronGeV PMConstants.ElectroweakBounds.electronGeV PMSubstrate.SIUnits.electronMassGeV
    positivity
  rw [← Values.fermi_electronUnit]
  exact mul_pos (lt_trans (by norm_num) h.1) he

/-- `G_F` in `m_e⁻²` to about `2×10⁻⁶`: `3.0456453–3.0456507 × 10⁻¹²`. -/
theorem fermiME_tight : (3.0456453e-12 : ℝ) < (PMConstants.Values.fermi 1) ∧ (PMConstants.Values.fermi 1) < 3.0456507e-12 := by
  have h := Values.fermi_bounds
  have he : (2.611199276e-7 : ℝ) < Values.electronGeV ^ 2 ∧
      Values.electronGeV ^ 2 < (2.611199277e-7 : ℝ) := by
    unfold Values.electronGeV PMConstants.ElectroweakBounds.electronGeV PMSubstrate.SIUnits.electronMassGeV; norm_num
  rw [← Values.fermi_electronUnit]
  constructor <;> nlinarith [h.1, h.2, he.1, he.2]

/-- Broad enclosure of the Fermi constant in `m_e⁻²`. -/
theorem fermiME_bounds : (2.9e-12 : ℝ) < (PMConstants.Values.fermi 1) ∧ (PMConstants.Values.fermi 1) < (3.2e-12 : ℝ) := by
  have h := PMConstants.Values.fermi_bounds
  have he : (2.6e-7 : ℝ) < PMConstants.Values.electronGeV ^ 2 ∧
      PMConstants.Values.electronGeV ^ 2 < (2.62e-7 : ℝ) := by
    unfold PMConstants.Values.electronGeV PMConstants.ElectroweakBounds.electronGeV PMSubstrate.SIUnits.electronMassGeV; norm_num
  rw [← PMConstants.Values.fermi_electronUnit]
  change (2.9e-12 : ℝ) <
    PMConstants.Values.fermi PMConstants.Values.electronGeV *
    PMConstants.Values.electronGeV ^ 2 ∧
    PMConstants.Values.fermi PMConstants.Values.electronGeV *
    PMConstants.Values.electronGeV ^ 2 < (3.2e-12 : ℝ)
  constructor <;> nlinarith [h.1, h.2, he.1, he.2]

/-- Tighter enclosure of the Fermi constant in `m_e⁻²`. -/
theorem fermiME_bounds_tight : (3.04e-12 : ℝ) < (PMConstants.Values.fermi 1) ∧ (PMConstants.Values.fermi 1) < (3.05e-12 : ℝ) := by
  have h := PMConstants.Values.fermi_bounds
  have he : (2.6111e-7 : ℝ) < PMConstants.Values.electronGeV ^ 2 ∧
      PMConstants.Values.electronGeV ^ 2 < (2.6113e-7 : ℝ) := by
    unfold PMConstants.Values.electronGeV PMConstants.ElectroweakBounds.electronGeV PMSubstrate.SIUnits.electronMassGeV; norm_num
  rw [← PMConstants.Values.fermi_electronUnit]
  change (3.04e-12 : ℝ) <
    PMConstants.Values.fermi PMConstants.Values.electronGeV *
    PMConstants.Values.electronGeV ^ 2 ∧
    PMConstants.Values.fermi PMConstants.Values.electronGeV *
    PMConstants.Values.electronGeV ^ 2 < (3.05e-12 : ℝ)
  constructor <;> nlinarith [h.1, h.2, he.1, he.2]

end PMElementaryParticles.SharedUnits
