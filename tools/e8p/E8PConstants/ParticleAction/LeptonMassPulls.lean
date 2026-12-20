import E8Substrate.Values
import ParticleConstants.Values
import HadronConstants.CompositeMasses
import ParticleAction.Values

/-!
# Charged-lepton / pion measured pulls (moved from the ParticleAction leaf)

The E8 lepton and pion formulas and their E8-only enclosures are read through
`ParticleAction.Values`; the CODATA 2022 / PDG measured comparisons
live here. No measured number enters a theorem statement used by the derivation.

## Residuals

The canonical rows (`ParticleConstants.Values`) read muon about -2.3 sigma and tau within
0.1 sigma against CODATA 2022 / PDG 2024 (carried legs, `RowTemplate`).
-/

noncomputable section
namespace E8PConstants.LeptonMassPulls
open ParticleAction.Values
open HadronConstants.CompositeMasses

theorem muon_tension : -2.3 < (ParticleConstants.Values.muon - 206.7682827) / 0.0000046 ∧
    (ParticleConstants.Values.muon - 206.7682827) / 0.0000046 < -2.2 := by
  have h := ParticleConstants.Values.muon_value
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem tau_tension : -0.03 < (ParticleConstants.Values.tau * me - 1776.93) / 0.09 ∧
    (ParticleConstants.Values.tau * me - 1776.93) / 0.09 < 0.03 := by
  have h := ParticleConstants.Values.tau_value
  have hme : me = (0.51099895069 : ℝ) := by unfold me E8Substrate.Values.electronMassMeV; norm_num
  rw [hme]
  have hlo : (3477.36 : ℝ) * 0.51099895069 < ParticleConstants.Values.tau * 0.51099895069 := by
    nlinarith [h.1]
  have hhi : ParticleConstants.Values.tau * 0.51099895069 < (3477.37 : ℝ) * 0.51099895069 := by
    nlinarith [h.2]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num at hlo ⊢; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num at hhi ⊢; linarith

theorem pionPlus_mass : |(pionPlus * me - 139.57039) / 0.00018| < 0.2 := by
  have h := HadronConstants.CompositeMasses.pionPlus_mev_value
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ## Mass splittings (measured comparisons)

* `kaon_inversion`: the derived re-booked rows give `m_K⁰ − m_K⁺` in `(-2.82, -2.80)` MeV
  (opposite sign to PDG `497.611 − 493.677 = 3.934`; recorded, not hidden).
* `pion_splitting`: `m_π⁺ − m_π⁰` in `(4.5933, 4.5935)` MeV (PDG `4.5936(5)`, within `0.6σ`).
-/

theorem kaon_inversion : -2.82 < (kaon0 - kaonPlus) * me ∧ (kaon0 - kaonPlus) * me < -2.80 := by
  rw [sub_mul]
  constructor <;> linarith [HadronConstants.CompositeMasses.kaon0_mev_value,
    HadronConstants.CompositeMasses.kaonPlus_mev_value]

theorem pion_splitting : 4.5933 < (pionPlus - pion0) * me ∧ (pionPlus - pion0) * me < 4.5935 := by
  rw [sub_mul]
  constructor <;> linarith [HadronConstants.CompositeMasses.pionPlus_mev_value,
    HadronConstants.CompositeMasses.pion0_mev_value]

end E8PConstants.LeptonMassPulls
