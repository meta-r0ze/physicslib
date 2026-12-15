import HadronTransitions.MesonFiniteChannels
import HadronTransitions.KaonPionRatio
import ParticleTransfer.Values

/-!
# One charged-current normalization for the meson rates

Counting each factor once, the inclusive muonic width of a charged meson is

  `Γ(P → μν(γ)) = G_F² |q V|² f_P² m_P m_μ² (1 − m_μ²/m_P²)² / (8π) · (1 + δ_P)`,

* `G_F` from muon decay (E8, `(E8Constants.Values.fermi 1)`);
* `q² = 515/516`, ParticleTransfer's dressing of colour-carrier transitions, which muon decay does not carry
  (`ParticleTransfer.DressingInheritance`, `ParticleTransfer.Values.q2`);
* `|V|` the E8 CKM entry (`ParticleTransfer.Values.vud`; `KaonWidth.vusE8`, already inside `kaonWidthE8`);
* `δ_P` the full radiative correction, short plus long distance with hadronic structure,
  **supplied**: `δ_π = 0.0176(21)`, `δ_K = 0.0107(21)` (PDG review, Rosner, Stone and Van de Water,
  arXiv:1509.02220). Its short-distance part is the derived running
  (`ShortDistanceRunning.runningFactor_bounds`, `R − 1 = 0.0212` at `μ = m_p`).

It replaced the earlier pion-channel factor `32/33` and the shared `R` fixed by it, which stood in
for `|V_ud|²(1 + δ_π)` and fitted the pion by construction (both retired). In this
convention the residuals are the emission counts behind `f_π` (`1890`) and `f_K` (`1593`):
`tools/charged_current_normalization.py`.

* `pionMuLifetimeSeconds_bounds`: `2.61592–2.61602 × 10⁻⁸ s` (measured `τ_π/BR(μν(γ)) = 2.60362`).
* `kaonMuLifetimeSeconds_bounds`: `1.99692–1.99700 × 10⁻⁸ s` (measured `1.94777`).
* `kaonPionRatioRadiative_bounds`: `Γ_K/Γ_π` with `(1 + δ_K)/(1 + δ_π)`: `1.309978–1.309980`
  (measured `1.33672`); the dressing cancels in the ratio.
-/

noncomputable section
open HadronSubstrate HadronConstants
namespace HadronTransitions.ChargedCurrentRate
open HadronSubstrate
open ParticleAction

/-- Supplied full radiative corrections (arXiv:1509.02220). -/
def deltaPi : ℝ := 0.0176
def deltaK : ℝ := 0.0107

/-- The tree-level E8 pion lifetime in seconds, with no CKM or radiative factor. -/
def pionBaseSeconds : ℝ := PionWidth.pionLifetimeE8 * PhysicalUnits.electronTime

def pionMuLifetimeSeconds : ℝ :=
  pionBaseSeconds / (ParticleTransfer.Values.q2 * ParticleTransfer.Values.vud ^ 2 * (1 + deltaPi))

/-- The kaon carries `|V_us|²` inside `kaonWidthE8`. -/
def kaonMuLifetimeSeconds : ℝ :=
  KaonWidth.kaonLifetimeE8 * PhysicalUnits.electronTime / (ParticleTransfer.Values.q2 * (1 + deltaK))

def kaonPionRatioRadiative : ℝ := KaonPionRatio.kaonPionWidthRatio * ((1 + deltaK) / (1 + deltaPi))

/-- **The tree E8 pion lifetime is between `2.52303515` and `2.52307394 × 10⁻⁸` s.** -/
theorem pionBase_bounds : (2.52303515e-8 : ℝ) < pionBaseSeconds ∧ pionBaseSeconds < 2.52307394e-8 := by
  have hS : pionBaseSeconds =
      8 * Real.pi * ParticleAction.PhysicalUnits.electronTime /
        ((E8Constants.Values.fermi 1) ^ 2 * PionWidth.pionDecayConstantE8 ^ 2 *
          CompositeMasses.pionPlus * ParticleConstants.Values.muon ^ 2 *
          (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2) := by
    unfold pionBaseSeconds PionWidth.pionLifetimeE8 PionWidth.pionLifetime PionWidth.pionWidth
    generalize (E8Constants.Values.fermi 1) ^ 2 * PionWidth.pionDecayConstantE8 ^ 2 *
          CompositeMasses.pionPlus * ParticleConstants.Values.muon ^ 2 *
          (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 = N
    rw [one_div_div]
    ring
  -- `G_F` in `m_e⁻²`
  have hG := ParticleAction.Values.fermiME_tight
  -- `f_π = v/1890`
  have hf : (254.9416992 : ℝ) < PionWidth.pionDecayConstantE8 ∧
      PionWidth.pionDecayConstantE8 < (254.9416993 : ℝ) := by
    unfold PionWidth.pionDecayConstantE8 E8Constants.Values.vev E8Constants.ElectroweakE8.vev
    rw [show (((E8Substrate.E8Values.Delta : ℝ) ^ 2 +
        ((E8Substrate.E8Values.Delta - E8Substrate.E8Values.chi : Nat) : ℝ))) = 1890 by
      norm_num [E8Substrate.E8Values.Delta, E8Substrate.E8Values.chi]]
    have h := E8Constants.Values.vev_ratio_bounds
    constructor <;> nlinarith [h.1, h.2]
  -- `m_π`, `m_μ`
  have hmp : (273.13236 : ℝ) < CompositeMasses.pionPlus ∧ CompositeMasses.pionPlus < 273.13251 := by
    have h := CompositeMasses.pionPlus_mev_value
    simp only [ParticleAction.SharedUnits.me, E8Substrate.SIUnits.electronMassMeV] at h
    constructor <;> linarith [h.1, h.2]
  have hm := ParticleConstants.Values.muon_value
  have hGpos : (0 : ℝ) < (E8Constants.Values.fermi 1) := by linarith [hG.1]
  have hfpos : (0 : ℝ) < PionWidth.pionDecayConstantE8 := by linarith [hf.1]
  have hmppos : (0 : ℝ) < CompositeMasses.pionPlus := by linarith [hmp.1]
  have hmupos : (0 : ℝ) < ParticleConstants.Values.muon := by linarith [hm.1]
  -- phase-space factor `(1 − (m_μ/m_π)²)²`
  have hr1 : (0.7570254 : ℝ) <
      ParticleConstants.Values.muon / CompositeMasses.pionPlus := by
    rw [lt_div_iff₀ hmppos]; linarith [hm.1, hmp.2]
  have hr2 : ParticleConstants.Values.muon / CompositeMasses.pionPlus <
      (0.7570260 : ℝ) := by
    rw [div_lt_iff₀ hmppos]; linarith [hm.2, hmp.1]
  have hrpos : (0 : ℝ) < ParticleConstants.Values.muon / CompositeMasses.pionPlus :=
    div_pos hmupos hmppos
  have hq1 := pow_lt_pow_left₀ hr1 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
  have hq2 := pow_lt_pow_left₀ hr2 hrpos.le (by norm_num : (2 : ℕ) ≠ 0)
  have hF1 : (0.1822535 : ℝ) <
      (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 := by
    have h1 : (1 - (0.7570260 : ℝ) ^ 2) <
        1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2 := by
      linarith [hq2]
    have h2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
    have h3 : (0.1822535 : ℝ) < (1 - (0.7570260 : ℝ) ^ 2) ^ 2 := by norm_num
    linarith
  have hF2 : (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 <
      (0.1822544 : ℝ) := by
    have h1 : 1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2 <
        (1 - (0.7570254 : ℝ) ^ 2) := by
      linarith [hq1]
    have h0 : (0 : ℝ) ≤
        1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2 := by
      have : (0.7570260 : ℝ) ^ 2 < 1 := by norm_num
      linarith [hq2]
    have h2 := pow_lt_pow_left₀ h1 h0 (by norm_num : (2 : ℕ) ≠ 0)
    have h3 : (1 - (0.7570254 : ℝ) ^ 2) ^ 2 < 0.1822544 := by norm_num
    linarith
  have hFpos : (0 : ℝ) <
      (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 := by
    linarith [hF1]
  -- the product `N = G² f² m_π m_μ² F`
  have hNlo : (3.0456453e-12 : ℝ) ^ 2 * (254.9416992 : ℝ) ^ 2 * 273.13236 *
        (206.7682722 : ℝ) ^ 2 * 0.1822535 <
      (E8Constants.Values.fermi 1) ^ 2 * PionWidth.pionDecayConstantE8 ^ 2 *
        CompositeMasses.pionPlus * ParticleConstants.Values.muon ^ 2 *
        (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 := by
    gcongr <;> first | exact hG.1 | exact hf.1 | exact hmp.1 | exact hm.1
  have hNhi :
      (E8Constants.Values.fermi 1) ^ 2 * PionWidth.pionDecayConstantE8 ^ 2 *
        CompositeMasses.pionPlus * ParticleConstants.Values.muon ^ 2 *
        (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 <
      (3.0456507e-12 : ℝ) ^ 2 * (254.9416993 : ℝ) ^ 2 * 273.13251 *
        (206.7682723 : ℝ) ^ 2 * 0.1822544 := by
    gcongr <;> first | exact hG.2 | exact hf.2 | exact hmp.2 | exact hm.2
  have hNpos : (0 : ℝ) <
      (E8Constants.Values.fermi 1) ^ 2 * PionWidth.pionDecayConstantE8 ^ 2 *
        CompositeMasses.pionPlus * ParticleConstants.Values.muon ^ 2 *
        (1 - (ParticleConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 :=
    lt_trans (by norm_num) hNlo
  -- `π`, electron time
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have he := ParticleAction.Values.electronTime_tight
  have hepos : (0 : ℝ) < ParticleAction.PhysicalUnits.electronTime := by linarith [he.1]
  have hAlo := mul_lt_mul'' hp1 he.1 (by norm_num) (by norm_num)
  have hAhi := mul_lt_mul'' hp2 he.2 Real.pi_pos.le hepos.le
  rw [hS]
  constructor
  · rw [lt_div_iff₀ hNpos]
    calc (2.52303515e-8 : ℝ) * _
        < 2.52303515e-8 * ((3.0456507e-12 : ℝ) ^ 2 * (254.9416993 : ℝ) ^ 2 * 273.13251 *
            (206.7682723 : ℝ) ^ 2 * 0.1822544) := mul_lt_mul_of_pos_left hNhi (by norm_num)
      _ < 8 * ((3.14159265358979 : ℝ) * 1.28808866e-21) := by norm_num
      _ < 8 * (Real.pi * ParticleAction.PhysicalUnits.electronTime) :=
          mul_lt_mul_of_pos_left hAlo (by norm_num)
      _ = _ := by ring
  · rw [div_lt_iff₀ hNpos]
    calc 8 * Real.pi * ParticleAction.PhysicalUnits.electronTime
        = 8 * (Real.pi * ParticleAction.PhysicalUnits.electronTime) := by ring
      _ < 8 * ((3.14159265358980 : ℝ) * 1.28808867e-21) :=
          mul_lt_mul_of_pos_left hAhi (by norm_num)
      _ < 2.52307394e-8 * ((3.0456453e-12 : ℝ) ^ 2 * (254.9416992 : ℝ) ^ 2 * 273.13236 *
            (206.7682722 : ℝ) ^ 2 * 0.1822535) := by norm_num
      _ < 2.52307394e-8 * _ := mul_lt_mul_of_pos_left hNlo (by norm_num)


lemma vud_sq_bounds : (0.974490 : ℝ) ^ 2 < ParticleTransfer.Values.vud ^ 2 ∧
    ParticleTransfer.Values.vud ^ 2 < (0.974499 : ℝ) ^ 2 := by
  have h := ParticleTransfer.Values.vud_bounds
  exact ⟨pow_lt_pow_left₀ h.1 (by norm_num) (by norm_num),
    pow_lt_pow_left₀ h.2 (by linarith [h.1]) (by norm_num)⟩

theorem pionMuLifetimeSeconds_bounds :
    (2.61592e-8 : ℝ) < pionMuLifetimeSeconds ∧ pionMuLifetimeSeconds < 2.61602e-8 := by
  obtain ⟨b1, b2⟩ := pionBase_bounds
  obtain ⟨v1, v2⟩ := vud_sq_bounds
  have hq : ParticleTransfer.Values.q2 = 515 / 516 := ParticleTransfer.Values.q2_eq
  unfold pionMuLifetimeSeconds deltaPi
  rw [hq]
  set V := ParticleTransfer.Values.vud ^ 2
  have hD : 0 < 515 / 516 * V * (1 + 0.0176 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hD]; nlinarith
  · rw [div_lt_iff₀ hD]; nlinarith

lemma kaonLifetime_eq : KaonWidth.kaonLifetimeE8 * PhysicalUnits.electronTime =
    pionBaseSeconds / (ParticleTransfer.Values.vud ^ 2 * KaonPionRatio.kaonPionWidthRatio) := by
  have hv : ParticleTransfer.Values.vud ^ 2 ≠ 0 := by
    have h := ParticleTransfer.Values.vud_bounds
    exact pow_ne_zero 2 (by intro h0; rw [h0] at h; norm_num at h)
  have hp : PionWidth.pionWidthE8 ≠ 0 := by
    have h := PionWidth.pionWidthE8_bounds; intro h0; rw [h0] at h; norm_num at h
  have hk : KaonWidth.kaonWidthE8 ≠ 0 := by
    have h := KaonWidth.kaonWidthE8_bounds; intro h0; rw [h0] at h; norm_num at h
  have e1 : KaonWidth.kaonLifetimeE8 = 1 / KaonWidth.kaonWidthE8 := rfl
  have e2 : pionBaseSeconds = 1 / PionWidth.pionWidthE8 * PhysicalUnits.electronTime := rfl
  have e3 : KaonPionRatio.kaonPionWidthRatio =
      KaonWidth.kaonWidthE8 / (PionWidth.pionWidthE8 * ParticleTransfer.Values.vud ^ 2) := rfl
  rw [e1, e2, e3]
  generalize KaonWidth.kaonWidthE8 = k at hk ⊢
  generalize PionWidth.pionWidthE8 = w at hp ⊢
  generalize ParticleTransfer.Values.vud ^ 2 = V at hv ⊢
  field_simp

theorem kaonMuLifetimeSeconds_bounds :
    (1.99692e-8 : ℝ) < kaonMuLifetimeSeconds ∧ kaonMuLifetimeSeconds < 1.99700e-8 := by
  obtain ⟨b1, b2⟩ := pionBase_bounds
  obtain ⟨v1, v2⟩ := vud_sq_bounds
  obtain ⟨r1, r2⟩ := KaonPionRatio.kaonPionWidthRatio_bounds
  have hq : ParticleTransfer.Values.q2 = 515 / 516 := ParticleTransfer.Values.q2_eq
  unfold kaonMuLifetimeSeconds deltaK
  rw [kaonLifetime_eq, hq, div_div]
  set V := ParticleTransfer.Values.vud ^ 2
  set Rr := KaonPionRatio.kaonPionWidthRatio
  have hVR1 : (0.974490 : ℝ) ^ 2 * 1.318922 < V * Rr := mul_lt_mul'' v1 r1 (by norm_num) (by norm_num)
  have hVR2 : V * Rr < (0.974499 : ℝ) ^ 2 * 1.318923 := mul_lt_mul'' v2 r2 (by nlinarith) (by linarith)
  have hD : 0 < V * Rr * (515 / 516 * (1 + 0.0107 : ℝ)) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hD]; nlinarith
  · rw [div_lt_iff₀ hD]; nlinarith

theorem kaonPionRatioRadiative_bounds :
    (1.309978 : ℝ) < kaonPionRatioRadiative ∧ kaonPionRatioRadiative < 1.309980 := by
  obtain ⟨r1, r2⟩ := KaonPionRatio.kaonPionWidthRatio_bounds
  unfold kaonPionRatioRadiative deltaK deltaPi
  constructor <;> nlinarith

end HadronTransitions.ChargedCurrentRate
