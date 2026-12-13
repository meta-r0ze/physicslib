import E8Constants.Values
import E8Substrate.SIUnits
import E8Substrate.Impedance
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shared units and couplings

Constants used at every particle level (leptons, quarks, hadrons): the electron mass and `ħc`
unit inputs (CODATA 2022), Paper I's `α` and `α⁻¹` with their certified bounds, and `G_F` in
`m_e⁻²`. Split out of `PMHadrons.CompositeMasses` so the elementary-particle level does not import the
hadron level; `CompositeMasses` re-exports them.
-/

noncomputable section
namespace PMElementaryParticles.SharedUnits
open E8Substrate E8Constants


/-- Electron mass in MeV (`E8Substrate.SIUnits`, CODATA 2022). -/
def me : ℝ := E8Substrate.SIUnits.electronMassMeV
/-- `ħc` in MeV·fm (`E8Substrate.SIUnits`). -/
def hbarc : ℝ := E8Substrate.SIUnits.hbarcMeVFm

lemma pi_b : (3.14159265358979323846 : ℝ) < Real.pi ∧ Real.pi < 3.14159265358979323847 :=
  ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
lemma a_b : (0.007297352562 : ℝ) < E8Constants.Values.alpha ∧ E8Constants.Values.alpha < 0.007297352563 :=
  E8Constants.Values.alpha_bounds
lemma g_b : (137.035999212381397211 : ℝ) < E8Substrate.geometricIndex ∧ E8Substrate.geometricIndex < 137.035999212381397213 :=
  geometricIndex_bounds

theorem fermiME_pos : 0 < (E8Constants.Values.fermi 1) := by
  have h := Values.fermi_bounds
  have he : 0 < Values.electronGeV ^ 2 := by
    unfold Values.electronGeV E8Constants.ElectroweakBounds.electronGeV E8Substrate.SIUnits.electronMassGeV
    positivity
  rw [← Values.fermi_electronUnit]
  exact mul_pos (lt_trans (by norm_num) h.1) he

/-- `G_F` in `m_e⁻²` to about `2×10⁻⁶`: `3.0456453–3.0456507 × 10⁻¹²`. -/
theorem fermiME_tight : (3.0456453e-12 : ℝ) < (E8Constants.Values.fermi 1) ∧ (E8Constants.Values.fermi 1) < 3.0456507e-12 := by
  have h := Values.fermi_bounds
  have he : (2.611199276e-7 : ℝ) < Values.electronGeV ^ 2 ∧
      Values.electronGeV ^ 2 < (2.611199277e-7 : ℝ) := by
    unfold Values.electronGeV E8Constants.ElectroweakBounds.electronGeV E8Substrate.SIUnits.electronMassGeV; norm_num
  rw [← Values.fermi_electronUnit]
  constructor <;> nlinarith [h.1, h.2, he.1, he.2]

/-- Broad enclosure of the Fermi constant in `m_e⁻²`. -/
theorem fermiME_bounds : (2.9e-12 : ℝ) < (E8Constants.Values.fermi 1) ∧ (E8Constants.Values.fermi 1) < (3.2e-12 : ℝ) := by
  have h := E8Constants.Values.fermi_bounds
  have he : (2.6e-7 : ℝ) < E8Constants.Values.electronGeV ^ 2 ∧
      E8Constants.Values.electronGeV ^ 2 < (2.62e-7 : ℝ) := by
    unfold E8Constants.Values.electronGeV E8Constants.ElectroweakBounds.electronGeV E8Substrate.SIUnits.electronMassGeV; norm_num
  rw [← E8Constants.Values.fermi_electronUnit]
  change (2.9e-12 : ℝ) <
    E8Constants.Values.fermi E8Constants.Values.electronGeV *
    E8Constants.Values.electronGeV ^ 2 ∧
    E8Constants.Values.fermi E8Constants.Values.electronGeV *
    E8Constants.Values.electronGeV ^ 2 < (3.2e-12 : ℝ)
  constructor <;> nlinarith [h.1, h.2, he.1, he.2]

/-- Tighter enclosure of the Fermi constant in `m_e⁻²`. -/
theorem fermiME_bounds_tight : (3.04e-12 : ℝ) < (E8Constants.Values.fermi 1) ∧ (E8Constants.Values.fermi 1) < (3.05e-12 : ℝ) := by
  have h := E8Constants.Values.fermi_bounds
  have he : (2.6111e-7 : ℝ) < E8Constants.Values.electronGeV ^ 2 ∧
      E8Constants.Values.electronGeV ^ 2 < (2.6113e-7 : ℝ) := by
    unfold E8Constants.Values.electronGeV E8Constants.ElectroweakBounds.electronGeV E8Substrate.SIUnits.electronMassGeV; norm_num
  rw [← E8Constants.Values.fermi_electronUnit]
  change (3.04e-12 : ℝ) <
    E8Constants.Values.fermi E8Constants.Values.electronGeV *
    E8Constants.Values.electronGeV ^ 2 ∧
    E8Constants.Values.fermi E8Constants.Values.electronGeV *
    E8Constants.Values.electronGeV ^ 2 < (3.05e-12 : ℝ)
  constructor <;> nlinarith [h.1, h.2, he.1, he.2]

end PMElementaryParticles.SharedUnits
