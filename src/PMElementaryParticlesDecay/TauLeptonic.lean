import PMElementaryParticlesDecay.MuonDecay
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The tau's leptonic widths on the Tier Ladder rows

Step 2 of the decay plan (TODO). The same contact width as the muon (`MuonDecay`), at the
tau row: `Gamma(tau -> l nu nubar) = G_F^2 m_tau^5 f(r_l) / (192 pi^3)` with `r_l = (m_l/m_tau)^2`.
The two daughter channels share their parent factor (`common_parent_cancels`).
The inter-parent comparison includes one-loop running and the first-order W factor:

* `muOverE`: `Gamma(tau -> mu)/Gamma(tau -> e) = f(r_mu)/f(r_e)`, the phase factors alone
  (`muOverE_bounds`: 0.9724-0.9727; PDG 2024 B_mu/B_e = 0.9762(28)).
* `contactUniversality` is the contact ratio. `universality` multiplies it by the parent
  correction (`universality_bounds`: 1.3458e6-1.3461e6).

Threshold running and the common parent factors are in `DecayPremises`. The daughter-dependent W and
one-loop radiative factors are below (`muOverE_true`, `muOverECorrected`); no tau two-loop
coefficient is inferred.
-/

noncomputable section
namespace PMElementaryParticlesDecay.TauLeptonic
open PMElementaryParticles

/-- `(m_mu/m_tau)^2` at the canonical rows. -/
def rMu : ℝ := (PMFermionConstants.RowTemplate.muon / PMFermionConstants.RowTemplate.tau) ^ 2
/-- `(m_e/m_tau)^2`. -/
def rE : ℝ := 1 / PMFermionConstants.RowTemplate.tau ^ 2

/-- `Gamma(tau -> mu nu nubar) / Gamma(tau -> e nu nubar)`. -/
def muOverE : ℝ := MassiveWidth.phase rMu / MassiveWidth.phase rE

/-- `Gamma(tau -> e nu nubar) / Gamma(mu -> e nu nubar)`. -/
def contactUniversality : ℝ :=
  (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon) ^ 5 * MassiveWidth.phase rE / MuonDecay.phaseFactor

/-- The ratios are ratios of the contact widths: `G_F` and `192 pi^3` cancel. -/
theorem muOverE_eq_widths (G : ℝ) (hG : G ≠ 0) :
    (G ^ 2 * PMFermionConstants.RowTemplate.tau ^ 5 / (192 * Real.pi ^ 3) * MassiveWidth.phase rMu) /
      (G ^ 2 * PMFermionConstants.RowTemplate.tau ^ 5 / (192 * Real.pi ^ 3) * MassiveWidth.phase rE) = muOverE := by
  have ht : PMFermionConstants.RowTemplate.tau ≠ 0 := by linarith [PMFermionConstants.RowTemplate.tau_value.1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold muOverE
  rw [mul_div_mul_left _ _ (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hG) (pow_ne_zero 5 ht))
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hpi)))]

theorem tau_ratio_bounds :
    (16.8176 : ℝ) < PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon ∧
      PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon < 16.8178 := by
  have ht := PMFermionConstants.RowTemplate.tau_value
  have hm := PMFermionConstants.RowTemplate.muon_value
  have hmpos : (0 : ℝ) < PMFermionConstants.RowTemplate.muon := by linarith [hm.1]
  constructor
  · rw [lt_div_iff₀ hmpos]; nlinarith
  · rw [div_lt_iff₀ hmpos]; nlinarith

theorem rMu_bounds : (0.0035356 : ℝ) < rMu ∧ rMu < 0.0035357 := by
  have ht := PMFermionConstants.RowTemplate.tau_value
  have hm := PMFermionConstants.RowTemplate.muon_value
  have htpos : (0 : ℝ) < PMFermionConstants.RowTemplate.tau := by linarith [ht.1]
  have hmpos : (0 : ℝ) < PMFermionConstants.RowTemplate.muon := by linarith [hm.1]
  have hm2lo : (206.7682722 : ℝ) ^ 2 < PMFermionConstants.RowTemplate.muon ^ 2 :=
    pow_lt_pow_left₀ hm.1 (by norm_num) (by norm_num)
  have hm2hi : PMFermionConstants.RowTemplate.muon ^ 2 < (206.7682723 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hm.2 hmpos.le (by norm_num)
  have ht2lo : (3477.36 : ℝ) ^ 2 < PMFermionConstants.RowTemplate.tau ^ 2 :=
    pow_lt_pow_left₀ ht.1 (by norm_num) (by norm_num)
  have ht2hi : PMFermionConstants.RowTemplate.tau ^ 2 < (3477.37 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ ht.2 htpos.le (by norm_num)
  have ht2 : (0 : ℝ) < PMFermionConstants.RowTemplate.tau ^ 2 := by positivity
  unfold rMu
  rw [div_pow]
  constructor
  · rw [lt_div_iff₀ ht2]; nlinarith
  · rw [div_lt_iff₀ ht2]; nlinarith

theorem rE_bounds : (8.2698e-8 : ℝ) < rE ∧ rE < 8.2700e-8 := by
  have ht := PMFermionConstants.RowTemplate.tau_value
  have htpos : (0 : ℝ) < PMFermionConstants.RowTemplate.tau := by linarith [ht.1]
  have ht2lo : (3477.36 : ℝ) ^ 2 < PMFermionConstants.RowTemplate.tau ^ 2 :=
    pow_lt_pow_left₀ ht.1 (by norm_num) (by norm_num)
  have ht2hi : PMFermionConstants.RowTemplate.tau ^ 2 < (3477.37 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ ht.2 htpos.le (by norm_num)
  have ht2 : (0 : ℝ) < PMFermionConstants.RowTemplate.tau ^ 2 := by positivity
  unfold rE
  constructor
  · rw [lt_div_iff₀ ht2]; nlinarith
  · rw [div_lt_iff₀ ht2]; nlinarith

theorem log_rMu_bounds : (-6 : ℝ) < Real.log rMu ∧ Real.log rMu < -5 := by
  have hr := rMu_bounds
  have hrpos : 0 < rMu := by linarith [hr.1]
  have e1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have e2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  constructor
  · have he : Real.exp (-6) < rMu := by
      have h6 : Real.exp (-6) = 1 / Real.exp 1 ^ 6 := by
        rw [← Real.exp_nat_mul, Real.exp_neg]; norm_num
      rw [h6]
      have hp : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
      have hpos : (0 : ℝ) < Real.exp 1 ^ 6 := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith [hr.1]
    have := Real.log_lt_log (Real.exp_pos _) he
    rwa [Real.log_exp] at this
  · have he : rMu < Real.exp (-5) := by
      have h5 : Real.exp (-5) = 1 / Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul, Real.exp_neg]; norm_num
      rw [h5]
      have hp : Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 := pow_lt_pow_left₀ e2 (Real.exp_pos 1).le (by norm_num)
      have hpos : (0 : ℝ) < Real.exp 1 ^ 5 := by positivity
      rw [lt_div_iff₀ hpos]
      nlinarith [hr.2]
    have := Real.log_lt_log hrpos he
    rwa [Real.log_exp] at this

theorem log_rE_bounds : (-17 : ℝ) < Real.log rE ∧ Real.log rE < -16 := by
  have hr := rE_bounds
  have hrpos : 0 < rE := by linarith [hr.1]
  have e1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have e2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  constructor
  · have he : Real.exp (-17) < rE := by
      have h17 : Real.exp (-17) = 1 / Real.exp 1 ^ 17 := by
        rw [← Real.exp_nat_mul, Real.exp_neg]; norm_num
      rw [h17]
      have hp : (2.7182818283 : ℝ) ^ 17 < Real.exp 1 ^ 17 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
      have hpos : (0 : ℝ) < Real.exp 1 ^ 17 := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith [hr.1]
    have := Real.log_lt_log (Real.exp_pos _) he
    rwa [Real.log_exp] at this
  · have he : rE < Real.exp (-16) := by
      have h16 : Real.exp (-16) = 1 / Real.exp 1 ^ 16 := by
        rw [← Real.exp_nat_mul, Real.exp_neg]; norm_num
      rw [h16]
      have hp : Real.exp 1 ^ 16 < (2.7182818286 : ℝ) ^ 16 := pow_lt_pow_left₀ e2 (Real.exp_pos 1).le (by norm_num)
      have hpos : (0 : ℝ) < Real.exp 1 ^ 16 := by positivity
      rw [lt_div_iff₀ hpos]
      nlinarith [hr.2]
    have := Real.log_lt_log hrpos he
    rwa [Real.log_exp] at this

theorem phase_rMu_bounds : (0.9724 : ℝ) < MassiveWidth.phase rMu ∧ MassiveWidth.phase rMu < 0.97263 := by
  have hr := rMu_bounds
  have hl := log_rMu_bounds
  have hrpos : 0 < rMu := by linarith [hr.1]
  have hr2 : 0 < rMu ^ 2 := by positivity
  have t1 : 60 * rMu ^ 2 < -12 * rMu ^ 2 * Real.log rMu := by nlinarith [hl.2]
  have t2 : -12 * rMu ^ 2 * Real.log rMu < 72 * rMu ^ 2 := by nlinarith [hl.1]
  have r2l : (1.2500e-5 : ℝ) < rMu ^ 2 := by
    nlinarith [pow_lt_pow_left₀ hr.1 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)]
  have r2u : rMu ^ 2 < (1.2502e-5 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (2 : ℕ) ≠ 0)]
  have r3 : 0 < rMu ^ 3 := by positivity
  have r3u : rMu ^ 3 < (4.5e-8 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (3 : ℕ) ≠ 0)]
  have r4 : 0 < rMu ^ 4 := by positivity
  have r4u : rMu ^ 4 < (1.6e-10 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (4 : ℕ) ≠ 0)]
  unfold MassiveWidth.phase
  constructor <;> nlinarith [hr.1, hr.2]

theorem phase_rE_bounds :
    (0.99999933 : ℝ) < MassiveWidth.phase rE ∧ MassiveWidth.phase rE < 0.99999934 := by
  have hr := rE_bounds
  have hl := log_rE_bounds
  have hrpos : 0 < rE := by linarith [hr.1]
  have hr2 : 0 < rE ^ 2 := by positivity
  have t1 : 192 * rE ^ 2 < -12 * rE ^ 2 * Real.log rE := by nlinarith [hl.2]
  have t2 : -12 * rE ^ 2 * Real.log rE < 204 * rE ^ 2 := by nlinarith [hl.1]
  have r2u : rE ^ 2 < (7e-15 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (2 : ℕ) ≠ 0)]
  have r3 : 0 < rE ^ 3 := by positivity
  have r3u : rE ^ 3 < (1e-21 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (3 : ℕ) ≠ 0)]
  have r4 : 0 < rE ^ 4 := by positivity
  have r4u : rE ^ 4 < (1e-28 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (4 : ℕ) ≠ 0)]
  unfold MassiveWidth.phase
  constructor <;> nlinarith [hr.1, hr.2]

/-- **B_mu/B_e at the rows**: 0.9724-0.9727 (PDG 2024: 0.9762(28)). -/
theorem muOverE_bounds : (0.9724 : ℝ) < muOverE ∧ muOverE < 0.9727 := by
  have hm := phase_rMu_bounds
  have he := phase_rE_bounds
  have hepos : (0 : ℝ) < MassiveWidth.phase rE := by linarith [he.1]
  unfold muOverE
  constructor
  · rw [lt_div_iff₀ hepos]; nlinarith
  · rw [div_lt_iff₀ hepos]; nlinarith

/-- **Lepton universality at the rows**: `Gamma(tau -> e)/Gamma(mu -> e)` = 1.3455e6-1.3457e6. -/
theorem contactUniversality_bounds : (1.3455e6 : ℝ) < contactUniversality ∧ contactUniversality < 1.3457e6 := by
  have hq := tau_ratio_bounds
  have he := phase_rE_bounds
  have hf := MuonDecay.phase_bounds
  have hqpos : (0 : ℝ) < PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon := by linarith [hq.1]
  have hq5lo : (16.8176 : ℝ) ^ 5 < (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon) ^ 5 :=
    pow_lt_pow_left₀ hq.1 (by norm_num) (by norm_num)
  have hq5hi : (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon) ^ 5 < (16.8178 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hq.2 hqpos.le (by norm_num)
  have hfpos : (0 : ℝ) < MuonDecay.phaseFactor := by linarith [hf.1]
  have hepos : (0 : ℝ) < MassiveWidth.phase rE := by linarith [he.1]
  have hNlo : (16.8176 : ℝ) ^ 5 * 0.99999933 <
      (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon) ^ 5 * MassiveWidth.phase rE :=
    mul_lt_mul'' hq5lo he.1 (by norm_num) (by norm_num)
  have hNhi : (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon) ^ 5 * MassiveWidth.phase rE <
      (16.8178 : ℝ) ^ 5 * 0.99999934 :=
    mul_lt_mul'' hq5hi he.2 (pow_pos hqpos 5).le hepos.le
  unfold contactUniversality
  constructor
  · rw [lt_div_iff₀ hfpos]
    calc (1.3455e6 : ℝ) * MuonDecay.phaseFactor < 1.3455e6 * 0.99981296 := by nlinarith [hf.2]
      _ < (16.8176 : ℝ) ^ 5 * 0.99999933 := by norm_num
      _ < _ := hNlo
  · rw [div_lt_iff₀ hfpos]
    calc _ < (16.8178 : ℝ) ^ 5 * 0.99999934 := hNhi
      _ < 1.3457e6 * 0.99981294 := by norm_num
      _ < (1.3457e6 : ℝ) * MuonDecay.phaseFactor := by nlinarith [hf.1]

/-! ## Common parent factors

[Named running prescription] Match continuously at the muon threshold and run
with two charged Dirac leptons up to the tau threshold. `bContent 0 4 0 = -8/3`
is algebraic; threshold matching and using this leading-log prescription are
model inputs. `LeptonScreening.deltaAlphaLept` is a high-scale three-lepton
formula and does not by itself prove this threshold prescription.

The radiative factor here is consistently ONE LOOP in both numerator and
denominator, with the same F1 identification as the muon. No unproved tau H2
coefficient is introduced. The W factor is A's massless first-order factor.
Both common parent factors cancel in B_mu/B_e. The daughter-dependent radiative
and W factors are below.
-/

def tauAlphaInv : ℝ := MuonDecay.runningAlphaInv -
  4 / (3 * Real.pi) * Real.log (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon)

def tauAPi : ℝ := 1 / (Real.pi * tauAlphaInv)

def tauWFactor : ℝ := WPropagator.firstOrder
  (PMFermionConstants.RowTemplate.tau * PMConstants.ElectroweakBounds.electronGeV)
  (PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling PMConstants.ElectroweakBounds.electronGeV)

def parentCorrection : ℝ :=
  RadiativeFactor.oneLoop tauAPi / RadiativeFactor.oneLoop MuonDecay.aPi *
    (tauWFactor / MuonDecay.wFactor)

/-- The two-Dirac-lepton beta coefficient; the matching prescription is separate. -/
theorem tau_running_coefficient : (PMAction.RunningCoefficients.bContent 0 4 0 : ℚ) = -8/3 := by
  rw [PMAction.RunningCoefficients.bContent_formula]
  norm_num

theorem log_parent_ratio_bounds :
    (2 : ℝ) < Real.log (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon) ∧
    Real.log (PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon) < 3 := by
  have hr := tau_ratio_bounds
  have hrpos : 0 < PMFermionConstants.RowTemplate.tau / PMFermionConstants.RowTemplate.muon := by linarith
  have he2 : Real.exp (2 : ℝ) < 8 := by
    have h := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : (2:ℕ) ≠ 0)
    have e : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; nlinarith
  have he3 : (19 : ℝ) < Real.exp 3 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num : (0:ℝ) ≤ 2.7182818283) (by norm_num : (3:ℕ) ≠ 0)
    have e : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; linarith
  exact ⟨(Real.lt_log_iff_exp_lt hrpos).mpr (by linarith),
    (Real.log_lt_iff_lt_exp hrpos).mpr (by linarith)⟩

theorem tauAlphaInv_bounds : (134.58 : ℝ) < tauAlphaInv ∧ tauAlphaInv < 135.07 := by
  have hi := MuonDecay.runningAlphaInv_bounds
  have hl := log_parent_ratio_bounds
  have hc : (0.42 : ℝ) < 4/(3*Real.pi) ∧ 4/(3*Real.pi) < 0.44 := by
    constructor
    · rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4]
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]
  have hp := mul_lt_mul'' hc.1 hl.1 (by norm_num) (by norm_num)
  have hq := mul_lt_mul'' hc.2 hl.2 (by linarith) (by linarith)
  unfold tauAlphaInv
  constructor <;> linarith

theorem tauAPi_bounds : (0.002356 : ℝ) < tauAPi ∧ tauAPi < 0.002366 := by
  have hb := tauAlphaInv_bounds
  have hpos : 0 < Real.pi * tauAlphaInv := mul_pos Real.pi_pos (by linarith)
  have hlo := mul_lt_mul'' Real.pi_gt_d4 hb.1 (by norm_num) (by norm_num)
  have hhi := mul_lt_mul'' Real.pi_lt_d4 hb.2 Real.pi_pos.le (by linarith)
  unfold tauAPi
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem oneLoop_parent_bounds :
    ((0.995717 : ℝ) < RadiativeFactor.oneLoop tauAPi ∧ RadiativeFactor.oneLoop tauAPi < 0.995737) ∧
    ((0.995760 : ℝ) < RadiativeFactor.oneLoop MuonDecay.aPi ∧ RadiativeFactor.oneLoop MuonDecay.aPi < 0.995762) := by
  have ht := tauAPi_bounds
  have hm := MuonDecay.aPi_bounds
  have hH : (-1.8099 : ℝ) < 25/8 - Real.pi^2/2 ∧ 25/8 - Real.pi^2/2 < -1.8098 := by
    constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have ht0 : 0 < tauAPi := by linarith
  have hm0 : 0 < MuonDecay.aPi := by linarith
  have l1 := mul_lt_mul_of_pos_right hH.1 ht0
  have u1 := mul_lt_mul_of_pos_right hH.2 ht0
  have l2 := mul_lt_mul_of_pos_right hH.1 hm0
  have u2 := mul_lt_mul_of_pos_right hH.2 hm0
  unfold RadiativeFactor.oneLoop
  constructor <;> constructor <;> nlinarith

theorem tauWFactor_bounds : (1.00030 : ℝ) < tauWFactor ∧ tauWFactor < 1.000305 := by
  have ht := PMFermionConstants.RowTemplate.tau_value
  have hw := PMConstants.ElectroweakBounds.w_squared_bounds
  have he : PMConstants.ElectroweakBounds.electronGeV = 0.00051099895069 := by
    rw [PMConstants.ElectroweakBounds.electronGeV, PMSubstrate.SIUnits.electronMassGeV_eq,
      ← PMSubstrate.SIUnits.electronMassMeVRat_cast]
    norm_num [PMSubstrate.SIUnits.electronMassMeVRat]
  have hp : 0 < PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling PMConstants.ElectroweakBounds.electronGeV := by nlinarith [hw.1]
  have ml : (3477.36 * 0.00051099895069 : ℝ)^2 <
      (PMFermionConstants.RowTemplate.tau * 0.00051099895069)^2 := by nlinarith [sq_nonneg (PMFermionConstants.RowTemplate.tau - 3477.36)]
  have mh : (PMFermionConstants.RowTemplate.tau * 0.00051099895069)^2 <
      (3477.37 * 0.00051099895069 : ℝ)^2 := by
    exact pow_lt_pow_left₀ (by nlinarith) (by nlinarith [ht.1]) (by norm_num)
  unfold tauWFactor WPropagator.firstOrder
  rw [he] at hw hp ⊢
  constructor
  · have h : (0.00030 : ℝ) < 3/5 * (PMFermionConstants.RowTemplate.tau * 0.00051099895069)^2 /
        PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling 0.00051099895069 := by
      rw [lt_div_iff₀ hp]; nlinarith [hw.2]
    linarith
  · have h : 3/5 * (PMFermionConstants.RowTemplate.tau * 0.00051099895069)^2 /
        PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling 0.00051099895069 < (0.000305 : ℝ) := by
      rw [div_lt_iff₀ hp]; nlinarith [hw.1]
    linarith

theorem parentCorrection_bounds : (1.00025 : ℝ) < parentCorrection ∧ parentCorrection < 1.00029 := by
  obtain ⟨ht, hm⟩ := oneLoop_parent_bounds
  have hw := tauWFactor_bounds
  have hmW := MuonDecay.wFactor_bounds
  have hmp : 0 < RadiativeFactor.oneLoop MuonDecay.aPi := by linarith
  have hwp : 0 < MuonDecay.wFactor := by linarith
  have hl : (0.999954 : ℝ) < RadiativeFactor.oneLoop tauAPi / RadiativeFactor.oneLoop MuonDecay.aPi := by
    rw [lt_div_iff₀ hmp]; nlinarith
  have hu : RadiativeFactor.oneLoop tauAPi / RadiativeFactor.oneLoop MuonDecay.aPi < (0.999977 : ℝ) := by
    rw [div_lt_iff₀ hmp]; nlinarith
  have wl : (1.000298 : ℝ) < tauWFactor / MuonDecay.wFactor := by
    rw [lt_div_iff₀ hwp]; nlinarith
  have wu : tauWFactor / MuonDecay.wFactor < (1.000304 : ℝ) := by
    rw [div_lt_iff₀ hwp]; nlinarith
  unfold parentCorrection
  constructor
  · have h := mul_lt_mul'' hl wl (by norm_num) (by norm_num)
    nlinarith
  · have h := mul_lt_mul'' hu wu (by linarith) (by linarith)
    nlinarith

/-- Corrected parent ratio, at common one-loop radiative order and first-order W order. -/
def universality : ℝ := contactUniversality * parentCorrection

/-- Certified corrected ratio. Against 1.3486(38)e6 its pull is between -0.737 and -0.657.
B_mu/B_e is unchanged by the common parent factors: the existing bound gives pulls
between -1.358 and -1.250 against 0.9762(28). These are interval pulls, not fitted values. -/
theorem universality_bounds : (1.3458e6 : ℝ) < universality ∧ universality < 1.3461e6 := by
  have hc := contactUniversality_bounds
  have hf := parentCorrection_bounds
  unfold universality
  constructor
  · have h := mul_lt_mul'' hc.1 hf.1 (by norm_num) (by norm_num)
    nlinarith
  · have h := mul_lt_mul'' hc.2 hf.2 (by linarith) (by linarith)
    nlinarith

/-! ## Daughter-dependent factors (T1-T3)

Each daughter `d` has its own W factor `Φ_d` (`WPropagator.w_interval` at `ε_τ = m_τ²/M_W²`, with the
daughter's first moment and longitudinal term) and its own one-loop function
`g(x_d) = 25/4 − π² + Δ_d` (the massive-daughter one-loop inclusive integral). The width is
`Γ_d ∝ f(x_d) Φ_d + (α_τ/2π) g(x_d) + f(x_d) h_d`, with `h_d` the higher orders. -/

/-- `ε_τ = m_τ²/M_W²` (E8 `M_W`). -/
def tauEps : ℝ :=
  (PMFermionConstants.RowTemplate.tau * PMConstants.ElectroweakBounds.electronGeV) ^ 2 /
    PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling
      PMConstants.ElectroweakBounds.electronGeV

theorem tauWFactor_eq : tauWFactor = 1 + 3 / 5 * tauEps := by
  unfold tauWFactor WPropagator.firstOrder tauEps
  ring

theorem tauEps_bounds : (5e-4 : ℝ) < tauEps ∧ tauEps < 5.0834e-4 := by
  have h := tauWFactor_bounds
  rw [tauWFactor_eq] at h
  constructor <;> linarith [h.1, h.2]

/-- **T1, the muon daughter's W factor**: `m₁ ∈ [0.305, 0.308]`, `L ∈ [−5e-6, 0]` (values of defined
continuum integrals: `0.30636`, `−3.4e-6`, `tools/w_factor_check.py`). -/
theorem w_mu_daughter (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Set.Icc 0 1))
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ y) (hn : ∫ y in (0 : ℝ)..1, ρ y = 1)
    (hm : (0.305 : ℝ) ≤ ∫ y in (0 : ℝ)..1, y * ρ y ∧ ∫ y in (0 : ℝ)..1, y * ρ y ≤ 0.308)
    (L : ℝ) (hL : (-5e-6 : ℝ) ≤ L ∧ L ≤ 0) :
    (1.0003 : ℝ) ≤ (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - tauEps * y)) ^ 2) + L ∧
      (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - tauEps * y)) ^ 2) + L ≤ 1.0003163 := by
  obtain ⟨e1, e2⟩ := tauEps_bounds
  have h := WPropagator.w_interval ρ hc h0 hn (ε := tauEps) (εl := 5e-4) (εh := 5.0834e-4)
    ⟨e1.le, e2.le⟩ (by norm_num) (by norm_num) hm (by norm_num) hL
  constructor <;> linarith [h.1, h.2]

/-- **T1, the electron daughter's W factor**: `m₁ ∈ [0.299, 0.301]`, `|L| ≤ 1e-9`. -/
theorem w_e_daughter (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Set.Icc 0 1))
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ y) (hn : ∫ y in (0 : ℝ)..1, ρ y = 1)
    (hm : (0.299 : ℝ) ≤ ∫ y in (0 : ℝ)..1, y * ρ y ∧ ∫ y in (0 : ℝ)..1, y * ρ y ≤ 0.301)
    (L : ℝ) (hL : (-1e-9 : ℝ) ≤ L ∧ L ≤ 1e-9) :
    (1.000298 : ℝ) ≤ (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - tauEps * y)) ^ 2) + L ∧
      (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - tauEps * y)) ^ 2) + L ≤ 1.0003092 := by
  obtain ⟨e1, e2⟩ := tauEps_bounds
  have h := WPropagator.w_interval ρ hc h0 hn (ε := tauEps) (εl := 5e-4) (εh := 5.0834e-4)
    ⟨e1.le, e2.le⟩ (by norm_num) (by norm_num) hm (by norm_num) hL
  constructor <;> linarith [h.1, h.2]

/-- The ratio bound on plain reals. -/
theorem ratio_bounds (fm fe A Xm Xe Φm Φe hm he : ℝ)
    (fm1 : (0.9724 : ℝ) < fm) (fm2 : fm < 0.97263) (fe1 : (0.99999933 : ℝ) < fe)
    (fe2 : fe < 0.99999934) (A1 : (0.001178 : ℝ) < A) (A2 : A < 0.001183)
    (xm1 : (-3.3597 : ℝ) ≤ Xm) (xm2 : Xm ≤ -3.3196) (xe1 : (-3.6197 : ℝ) ≤ Xe) (xe2 : Xe ≤ -3.6195)
    (hΦm : (1.0003 : ℝ) ≤ Φm ∧ Φm ≤ 1.0003163) (hΦe : (1.000298 : ℝ) ≤ Φe ∧ Φe ≤ 1.0003092)
    (hhm : (-1e-5 : ℝ) ≤ hm ∧ hm ≤ 1e-5) (hhe : (-1e-5 : ℝ) ≤ he ∧ he ≤ 1e-5) :
    (0.9725 : ℝ) < (fm * Φm + A * Xm + fm * hm) / (fe * Φe + A * Xe + fe * he) ∧
      (fm * Φm + A * Xm + fm * hm) / (fe * Φe + A * Xe + fe * he) < 0.9730 := by
  have P1l : (0.9724 : ℝ) * 1.0003 ≤ fm * Φm := mul_le_mul fm1.le hΦm.1 (by norm_num) (by linarith)
  have P1u : fm * Φm ≤ (0.97263 : ℝ) * 1.0003163 :=
    mul_le_mul fm2.le hΦm.2 (by linarith) (by norm_num)
  have P2l : (0.001183 : ℝ) * (-3.3597) ≤ A * Xm := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ Xm + 3.3597)]
  have P2u : A * Xm ≤ (0.001178 : ℝ) * (-3.3196) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ -3.3196 - Xm)]
  have P3l : (-1e-5 : ℝ) ≤ fm * hm := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ fm) (by linarith [hhm.1] : (0 : ℝ) ≤ hm + 1e-5)]
  have P3u : fm * hm ≤ (1e-5 : ℝ) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ fm) (by linarith [hhm.2] : (0 : ℝ) ≤ 1e-5 - hm)]
  have Q1l : (0.99999933 : ℝ) * 1.000298 ≤ fe * Φe :=
    mul_le_mul fe1.le hΦe.1 (by norm_num) (by linarith)
  have Q1u : fe * Φe ≤ (0.99999934 : ℝ) * 1.0003092 :=
    mul_le_mul fe2.le hΦe.2 (by linarith) (by norm_num)
  have Q2l : (0.001183 : ℝ) * (-3.6197) ≤ A * Xe := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ Xe + 3.6197)]
  have Q2u : A * Xe ≤ (0.001178 : ℝ) * (-3.6195) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ -3.6195 - Xe)]
  have Q3l : (-1e-5 : ℝ) ≤ fe * he := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ fe) (by linarith [hhe.1] : (0 : ℝ) ≤ he + 1e-5)]
  have Q3u : fe * he ≤ (1e-5 : ℝ) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ fe) (by linarith [hhe.2] : (0 : ℝ) ≤ 1e-5 - he)]
  have hD : 0 < fe * Φe + A * Xe + fe * he := by linarith
  constructor
  · rw [lt_div_iff₀ hD]; linarith
  · rw [div_lt_iff₀ hD]; linarith

/-- **T3, `B_μ/B_e` with the daughter-dependent factors.** For W factors in the T1 intervals, the
massive-daughter one-loop shifts `Δ_μ ∈ [0.26, 0.30]`, `Δ_e ∈ [0, 1e-4]` (T2) and higher orders
`|h_d| ≤ 1e-5`, the ratio lies in `(0.9725, 0.9730)`. -/
theorem muOverE_true (Φm Φe Δm Δe hm he : ℝ)
    (hΦm : (1.0003 : ℝ) ≤ Φm ∧ Φm ≤ 1.0003163) (hΦe : (1.000298 : ℝ) ≤ Φe ∧ Φe ≤ 1.0003092)
    (hΔm : (0.26 : ℝ) ≤ Δm ∧ Δm ≤ 0.30) (hΔe : (0 : ℝ) ≤ Δe ∧ Δe ≤ 1e-4)
    (hhm : (-1e-5 : ℝ) ≤ hm ∧ hm ≤ 1e-5) (hhe : (-1e-5 : ℝ) ≤ he ∧ he ≤ 1e-5) :
    (0.9725 : ℝ) <
        (MassiveWidth.phase rMu * Φm + tauAPi / 2 * (25 / 4 - Real.pi ^ 2 + Δm) +
            MassiveWidth.phase rMu * hm) /
          (MassiveWidth.phase rE * Φe + tauAPi / 2 * (25 / 4 - Real.pi ^ 2 + Δe) +
            MassiveWidth.phase rE * he) ∧
      (MassiveWidth.phase rMu * Φm + tauAPi / 2 * (25 / 4 - Real.pi ^ 2 + Δm) +
            MassiveWidth.phase rMu * hm) /
          (MassiveWidth.phase rE * Φe + tauAPi / 2 * (25 / 4 - Real.pi ^ 2 + Δe) +
            MassiveWidth.phase rE * he) < 0.9730 := by
  obtain ⟨fm1, fm2⟩ := phase_rMu_bounds
  obtain ⟨fe1, fe2⟩ := phase_rE_bounds
  obtain ⟨a1, a2⟩ := tauAPi_bounds
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have q1 : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  exact ratio_bounds _ _ _ _ _ Φm Φe hm he fm1 fm2 fe1 fe2 (by linarith) (by linarith)
    (by linarith [hΔm.1]) (by linarith [hΔm.2]) (by linarith [hΔe.1]) (by linarith [hΔe.2])
    hΦm hΦe hhm hhe

/-- **The corrected `B_μ/B_e`** at the central values: `m₁ = 0.30636`, `L = −3.4e-6` (μ),
`m₁ = 0.3` (e), `Δ_μ = 0.283`, `Δ_e = 2.68e-5`. -/
def muOverECorrected : ℝ :=
  (MassiveWidth.phase rMu * (1 + 2 * tauEps * 0.30636 - 3.4e-6) +
      tauAPi / 2 * (25 / 4 - Real.pi ^ 2 + 0.283)) /
    (MassiveWidth.phase rE * (1 + 2 * tauEps * 0.3) +
      tauAPi / 2 * (25 / 4 - Real.pi ^ 2 + 2.68e-5))

/-- **`B_μ/B_e` = 0.9725-0.9730** (PDG 2024: 0.9762(28)). -/
theorem muOverECorrected_bounds : (0.9725 : ℝ) < muOverECorrected ∧ muOverECorrected < 0.9730 := by
  obtain ⟨e1, e2⟩ := tauEps_bounds
  have h := muOverE_true (1 + 2 * tauEps * 0.30636 - 3.4e-6) (1 + 2 * tauEps * 0.3) 0.283 2.68e-5 0 0
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  simpa only [muOverECorrected, mul_zero, add_zero] using h

/-- A common nonzero parent factor cancels from the two tau daughter channels. -/
theorem common_parent_cancels (f : ℝ) (hf : f ≠ 0) :
    (MassiveWidth.phase rMu * f) / (MassiveWidth.phase rE * f) = muOverE := by
  rw [mul_div_mul_right _ _ hf]
  rfl

end PMElementaryParticlesDecay.TauLeptonic
