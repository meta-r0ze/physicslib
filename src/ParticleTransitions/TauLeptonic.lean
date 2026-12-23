import ParticleTransitions.DaughterMoments
import ParticleTransitions.MuonDecay
import E8Action.LoopSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The tau's leptonic widths on the Tier Ladder rows

Step 2 of the decay plan (TODO). The same contact width as the muon (`MuonDecay`), at the
tau row: `Gamma(tau -> l nu nubar) = G_F^2 m_tau^5 f(r_l) / (192 pi^3)` with `r_l = (m_l/m_tau)^2`.
The two daughter channels share their parent factor (`common_parent_cancels`). The comparison uses
the loop series through three loops. The central value sets orders four to six to zero; the
true-value theorems take free `c₄, c₅, c₆` with `|c_n| ≤ 1000` and a tail below `1e-12`, bounded by
the shared `E8Action.LoopSeries.loopTail_bound`. The common two- and three-loop terms are bounded in
`ratio_bounds`.

* `muOverE`: `Gamma(tau -> mu)/Gamma(tau -> e) = f(r_mu)/f(r_e)`, the phase factors alone
  (`muOverE_bounds`: 0.9724-0.9727).
* `contactUniversality` is the contact ratio. `universality` uses the tau loop series and tau W
  factor over the muon radiative and W factors (`universality_bounds`: 1.3458e6-1.3461e6).

Threshold running is in `DecayPremises`. The daughter-dependent W factors and loop series are below
(`muOverE_true`, `muOverECorrected`); the two- and three-loop coefficients are common with the muon.
-/

noncomputable section
namespace ParticleTransitions.TauLeptonic
open ParticleAction
open E8Action.LoopSeries

/-- `(m_mu/m_tau)^2` at the canonical rows. -/
def rMu : ℝ := (ParticleConstants.RowTemplate.muon / ParticleConstants.RowTemplate.tau) ^ 2
/-- `(m_e/m_tau)^2`. -/
def rE : ℝ := 1 / ParticleConstants.RowTemplate.tau ^ 2

/-- `Gamma(tau -> mu nu nubar) / Gamma(tau -> e nu nubar)`. -/
def muOverE : ℝ := MassiveWidth.phase rMu / MassiveWidth.phase rE

/-- `Gamma(tau -> e nu nubar) / Gamma(mu -> e nu nubar)`. -/
def contactUniversality : ℝ :=
  (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 * MassiveWidth.phase rE / MuonDecay.phaseFactor

/-- The ratios are ratios of the contact widths: `G_F` and `192 pi^3` cancel. -/
theorem muOverE_eq_widths (G : ℝ) (hG : G ≠ 0) :
    (G ^ 2 * ParticleConstants.RowTemplate.tau ^ 5 / (192 * Real.pi ^ 3) * MassiveWidth.phase rMu) /
      (G ^ 2 * ParticleConstants.RowTemplate.tau ^ 5 / (192 * Real.pi ^ 3) * MassiveWidth.phase rE) = muOverE := by
  have ht : ParticleConstants.RowTemplate.tau ≠ 0 := by linarith [ParticleConstants.RowTemplate.tau_value.1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold muOverE
  rw [mul_div_mul_left _ _ (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hG) (pow_ne_zero 5 ht))
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hpi)))]

theorem tau_ratio_bounds :
    (16.8176 : ℝ) < ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon ∧
      ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon < 16.8178 := by
  have ht := ParticleConstants.RowTemplate.tau_value
  have hm := ParticleConstants.RowTemplate.muon_value
  have hmpos : (0 : ℝ) < ParticleConstants.RowTemplate.muon := by linarith [hm.1]
  constructor
  · rw [lt_div_iff₀ hmpos]; nlinarith
  · rw [div_lt_iff₀ hmpos]; nlinarith

theorem rMu_bounds : (0.0035356 : ℝ) < rMu ∧ rMu < 0.0035357 := by
  have ht := ParticleConstants.RowTemplate.tau_value
  have hm := ParticleConstants.RowTemplate.muon_value
  have htpos : (0 : ℝ) < ParticleConstants.RowTemplate.tau := by linarith [ht.1]
  have hmpos : (0 : ℝ) < ParticleConstants.RowTemplate.muon := by linarith [hm.1]
  have hm2lo : (206.7682722 : ℝ) ^ 2 < ParticleConstants.RowTemplate.muon ^ 2 :=
    pow_lt_pow_left₀ hm.1 (by norm_num) (by norm_num)
  have hm2hi : ParticleConstants.RowTemplate.muon ^ 2 < (206.7682723 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hm.2 hmpos.le (by norm_num)
  have ht2lo : (3477.36 : ℝ) ^ 2 < ParticleConstants.RowTemplate.tau ^ 2 :=
    pow_lt_pow_left₀ ht.1 (by norm_num) (by norm_num)
  have ht2hi : ParticleConstants.RowTemplate.tau ^ 2 < (3477.37 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ ht.2 htpos.le (by norm_num)
  have ht2 : (0 : ℝ) < ParticleConstants.RowTemplate.tau ^ 2 := by positivity
  unfold rMu
  rw [div_pow]
  constructor
  · rw [lt_div_iff₀ ht2]; nlinarith
  · rw [div_lt_iff₀ ht2]; nlinarith

theorem rE_bounds : (8.2698e-8 : ℝ) < rE ∧ rE < 8.2700e-8 := by
  have ht := ParticleConstants.RowTemplate.tau_value
  have htpos : (0 : ℝ) < ParticleConstants.RowTemplate.tau := by linarith [ht.1]
  have ht2lo : (3477.36 : ℝ) ^ 2 < ParticleConstants.RowTemplate.tau ^ 2 :=
    pow_lt_pow_left₀ ht.1 (by norm_num) (by norm_num)
  have ht2hi : ParticleConstants.RowTemplate.tau ^ 2 < (3477.37 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ ht.2 htpos.le (by norm_num)
  have ht2 : (0 : ℝ) < ParticleConstants.RowTemplate.tau ^ 2 := by positivity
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

/-- **B_mu/B_e at the rows**: 0.9724-0.9727. -/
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
  have hqpos : (0 : ℝ) < ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon := by linarith [hq.1]
  have hq5lo : (16.8176 : ℝ) ^ 5 < (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 :=
    pow_lt_pow_left₀ hq.1 (by norm_num) (by norm_num)
  have hq5hi : (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 < (16.8178 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hq.2 hqpos.le (by norm_num)
  have hfpos : (0 : ℝ) < MuonDecay.phaseFactor := by linarith [hf.1]
  have hepos : (0 : ℝ) < MassiveWidth.phase rE := by linarith [he.1]
  have hNlo : (16.8176 : ℝ) ^ 5 * 0.99999933 <
      (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 * MassiveWidth.phase rE :=
    mul_lt_mul'' hq5lo he.1 (by norm_num) (by norm_num)
  have hNhi : (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 * MassiveWidth.phase rE <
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

The tau parent and daughters use the loop series through three loops. The
one-loop coefficient carries the massive-daughter shift; the two- and three-loop
coefficients are common with the muon. Orders four to six are zero in the
central value; the interval lemma carries the common two- and three-loop bounds.
The W factor is the first-order factor. The daughter-dependent W factors are below.
-/

def tauAlphaInv : ℝ := MuonDecay.runningAlphaInv -
  4 / (3 * Real.pi) * Real.log (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon)

def tauAPi : ℝ := 1 / (Real.pi * tauAlphaInv)

/-- Orders four to six plus the tail in one tau channel. -/
def tauHigher (c4 c5 c6 rest : ℝ) : ℝ :=
  c4 * tauAPi ^ 4 + c5 * tauAPi ^ 5 + c6 * tauAPi ^ 6 + rest

/-- The daughter's loop coefficients. Orders two and three are common; only the one-loop
massive-daughter shift `Δ = g(x) - g(0)` is daughter-dependent. -/
def tauCoeff (Δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (25 / 8 - Real.pi ^ 2 / 2) + Δ / 2
  | 2 => MuonDecay.twoLoop
  | 3 => MuonDecay.threeLoop
  | _ => 0

theorem tauCoeff_truncate_eq (Δ : ℝ) :
    truncate (tauCoeff Δ) tauAPi 6 =
      tauAPi * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) +
        MuonDecay.twoLoop * tauAPi ^ 2 + MuonDecay.threeLoop * tauAPi ^ 3 := by
  rw [truncate]
  norm_num [tauCoeff, Finset.sum_range_succ]
  ring

def tauWFactor : ℝ := WPropagator.firstOrder
  (ParticleConstants.RowTemplate.tau * E8Constants.ElectroweakBounds.electronGeV)
  (E8Constants.GaugeSpectrum.wMassSquared E8Substrate.causalCoupling E8Constants.ElectroweakBounds.electronGeV)

/-- The two-Dirac-lepton beta coefficient; the matching prescription is separate. -/
theorem tau_running_coefficient : (E8Action.RunningCoefficients.bContent 0 4 0 : ℚ) = -8/3 := by
  rw [E8Action.RunningCoefficients.bContent_formula]
  norm_num

theorem log_parent_ratio_bounds :
    (2 : ℝ) < Real.log (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ∧
    Real.log (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) < 3 := by
  have hr := tau_ratio_bounds
  have hrpos : 0 < ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon := by linarith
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

/-- The truncated daughter series over `Δ ∈ [0, 1e-4]`, with a bound wide enough for the
universality ratio. -/
theorem tauTruncate_bounds {Δ : ℝ} (hΔ1 : (0 : ℝ) ≤ Δ) (hΔ2 : Δ ≤ 1e-4) :
    (-0.004283 : ℝ) < truncate (tauCoeff Δ) tauAPi 6 ∧
      truncate (tauCoeff Δ) tauAPi 6 < (-0.004226 : ℝ) := by
  have hA := tauAPi_bounds
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have hc1lo : (-1.8098023 : ℝ) ≤ (25 / 8 - Real.pi ^ 2 / 2) + Δ / 2 := by
    nlinarith [hp1, hp2, hΔ1]
  have hc1hi : (25 / 8 - Real.pi ^ 2 / 2) + Δ / 2 ≤ (-1.809752 : ℝ) := by
    nlinarith [hp1, hp2, hΔ2]
  have hc1np : (25 / 8 - Real.pi ^ 2 / 2) + Δ / 2 ≤ 0 := by linarith
  have hAprodlo1' : ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) * (0.002366 : ℝ) ≤
      ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) * tauAPi :=
    mul_le_mul_of_nonpos_left hA.2.le hc1np
  have hAprodlo1 : (0.002366 : ℝ) * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) ≤
      tauAPi * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) := by
    simpa [mul_comm] using hAprodlo1'
  have hAprodlo2 : (0.002366 : ℝ) * (-1.8098023 : ℝ) ≤
      (0.002366 : ℝ) * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) :=
    mul_le_mul_of_nonneg_left hc1lo (by norm_num)
  have hAprodlo : (0.002366 : ℝ) * (-1.8098023 : ℝ) ≤
      tauAPi * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) := hAprodlo2.trans hAprodlo1
  have hAprodhi1' : ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) * tauAPi ≤
      ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) * (0.002356 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1.le hc1np
  have hAprodhi1 : tauAPi * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) ≤
      (0.002356 : ℝ) * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) := by
    simpa [mul_comm] using hAprodhi1'
  have hAprodhi2 : (0.002356 : ℝ) * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) ≤
      (0.002356 : ℝ) * (-1.809752 : ℝ) :=
    mul_le_mul_of_nonneg_left hc1hi (by norm_num)
  have hAprodhi : tauAPi * ((25 / 8 - Real.pi ^ 2 / 2) + Δ / 2) ≤
      (0.002356 : ℝ) * (-1.809752 : ℝ) := hAprodhi1.trans hAprodhi2
  have hApos : (0 : ℝ) < tauAPi := by linarith [hA.1]
  have hB2lo : (0 : ℝ) ≤ MuonDecay.twoLoop * tauAPi ^ 2 := by
    unfold MuonDecay.twoLoop
    positivity
  have hA2hi : tauAPi ^ 2 < (0.002366 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hA.2 (by linarith [hA.1]) (by norm_num)
  have hB2hi : MuonDecay.twoLoop * tauAPi ^ 2 < (3.776e-5 : ℝ) := by
    unfold MuonDecay.twoLoop
    nlinarith [hA2hi]
  have hA3hi : tauAPi ^ 3 ≤ (0.002366 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith [hA.1]) hA.2.le 3
  have hC3lo : (-2.70e-7 : ℝ) ≤ MuonDecay.threeLoop * tauAPi ^ 3 := by
    unfold MuonDecay.threeLoop
    nlinarith [hA3hi]
  have hA3lo : (0.002356 : ℝ) ^ 3 ≤ tauAPi ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hA.1.le 3
  have hC3hi : MuonDecay.threeLoop * tauAPi ^ 3 ≤ (-2.10e-7 : ℝ) := by
    unfold MuonDecay.threeLoop
    nlinarith [hA3lo]
  constructor
  · rw [tauCoeff_truncate_eq]
    unfold MuonDecay.twoLoop MuonDecay.threeLoop
    nlinarith [hAprodlo, hB2lo, hC3lo]
  · rw [tauCoeff_truncate_eq]
    unfold MuonDecay.twoLoop MuonDecay.threeLoop
    nlinarith [hAprodhi, hB2hi, hC3hi]

/-- **Orders four to six in a tau channel.** The shared tail lemma gives
`|c4 a⁴ + c5 a⁵ + c6 a⁶| ≤ 3000 a0⁴`, and the tail is below `1e-12`; at
`a0 = tauAPi < 0.002366` the whole correction is below `1e-7`. -/
theorem tauHigher_bounds (c4 c5 c6 rest : ℝ)
    (hc4 : |c4| ≤ 1000) (hc5 : |c5| ≤ 1000) (hc6 : |c6| ≤ 1000)
    (hrest : |rest| ≤ 1e-12) :
    |tauHigher c4 c5 c6 rest| ≤ 1e-7 := by
  have hA := tauAPi_bounds
  have hApos : (0 : ℝ) < tauAPi := by linarith [hA.1]
  have htail : |c4 * tauAPi ^ 4 + c5 * tauAPi ^ 5 + c6 * tauAPi ^ 6| ≤
      3000 * (0.002366 : ℝ) ^ 4 :=
    (loopTail_bound (a := tauAPi) (a0 := 0.002366) (by norm_num) (by norm_num)
      (by rw [abs_of_pos hApos]; exact hA.2.le) hc4 hc5 hc6).2
  have hrestle : rest ≤ 1e-12 := (abs_le.mp hrest).2
  have hrestge : -1e-12 ≤ rest := (abs_le.mp hrest).1
  unfold tauHigher
  calc
    |c4 * tauAPi ^ 4 + c5 * tauAPi ^ 5 + c6 * tauAPi ^ 6 + rest|
        ≤ |c4 * tauAPi ^ 4 + c5 * tauAPi ^ 5 + c6 * tauAPi ^ 6| + |rest| := abs_add_le _ _
    _ ≤ 3000 * (0.002366 : ℝ) ^ 4 + 1e-12 := by
      linarith [htail, hrestle, hrestge, abs_nonneg rest]
    _ ≤ 1e-7 := by norm_num

/-- The truncated series plus the bounded orders four to six and tail. -/
theorem tauSeriesWith_bounds {Δ c4 c5 c6 rest : ℝ}
    (hΔ1 : (0 : ℝ) ≤ Δ) (hΔ2 : Δ ≤ 1e-4)
    (hc4 : |c4| ≤ 1000) (hc5 : |c5| ≤ 1000) (hc6 : |c6| ≤ 1000)
    (hrest : |rest| ≤ 1e-12) :
    (-0.004284 : ℝ) < truncate (tauCoeff Δ) tauAPi 6 + tauHigher c4 c5 c6 rest ∧
      truncate (tauCoeff Δ) tauAPi 6 + tauHigher c4 c5 c6 rest < (-0.004225 : ℝ) := by
  have hT := tauTruncate_bounds hΔ1 hΔ2
  have hH := tauHigher_bounds c4 c5 c6 rest hc4 hc5 hc6 hrest
  have hHlo : -(1e-7 : ℝ) ≤ tauHigher c4 c5 c6 rest := (abs_le.mp hH).1
  have hHhi : tauHigher c4 c5 c6 rest ≤ 1e-7 := (abs_le.mp hH).2
  constructor <;> linarith

theorem tauWFactor_bounds : (1.00030 : ℝ) < tauWFactor ∧ tauWFactor < 1.000305 := by
  have ht := ParticleConstants.RowTemplate.tau_value
  have hw := E8Constants.ElectroweakBounds.w_squared_bounds
  have he : E8Constants.ElectroweakBounds.electronGeV = 0.00051099895069 := by
    rw [E8Constants.ElectroweakBounds.electronGeV, E8Substrate.SIUnits.electronMassGeV_eq,
      ← E8Substrate.SIUnits.electronMassMeVRat_cast]
    norm_num [E8Substrate.SIUnits.electronMassMeVRat]
  have hp : 0 < E8Constants.GaugeSpectrum.wMassSquared E8Substrate.causalCoupling E8Constants.ElectroweakBounds.electronGeV := by nlinarith [hw.1]
  have ml : (3477.36 * 0.00051099895069 : ℝ)^2 <
      (ParticleConstants.RowTemplate.tau * 0.00051099895069)^2 := by nlinarith [sq_nonneg (ParticleConstants.RowTemplate.tau - 3477.36)]
  have mh : (ParticleConstants.RowTemplate.tau * 0.00051099895069)^2 <
      (3477.37 * 0.00051099895069 : ℝ)^2 := by
    exact pow_lt_pow_left₀ (by nlinarith) (by nlinarith [ht.1]) (by norm_num)
  unfold tauWFactor WPropagator.firstOrder
  rw [he] at hw hp ⊢
  constructor
  · have h : (0.00030 : ℝ) < 3/5 * (ParticleConstants.RowTemplate.tau * 0.00051099895069)^2 /
        E8Constants.GaugeSpectrum.wMassSquared E8Substrate.causalCoupling 0.00051099895069 := by
      rw [lt_div_iff₀ hp]; nlinarith [hw.2]
    linarith
  · have h : 3/5 * (ParticleConstants.RowTemplate.tau * 0.00051099895069)^2 /
        E8Constants.GaugeSpectrum.wMassSquared E8Substrate.causalCoupling 0.00051099895069 < (0.000305 : ℝ) := by
      rw [div_lt_iff₀ hp]; nlinarith [hw.1]
    linarith

/-- Published massive-daughter shifts evaluated on the two placed mass ratios. -/
def electronShift : ℝ := DaughterCorrection.shift rE
def muonShift : ℝ := DaughterCorrection.shift rMu

theorem electronShift_bounds : 2.61e-5 < electronShift ∧ electronShift < 2.82e-5 :=
  DaughterCorrection.tauElectron rE_bounds log_rE_bounds

theorem muonShift_bounds : 0.281 < muonShift ∧ muonShift < 0.285 :=
  DaughterCorrection.tauMuon rMu_bounds

/-- Corrected universality ratio: the tau-electron channel through the loop series and the
tau W factor, over the muon channel with its radiative and W factors. -/
def universality : ℝ :=
  (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 *
    (MassiveWidth.phase rE * tauWFactor + truncate (tauCoeff electronShift) tauAPi 6) /
      (MuonDecay.phaseFactor * (MuonDecay.radiativeFactor * MuonDecay.wFactor))

/-- The muon-side factor with free orders four to six and a tail. -/
def muonRadiativeWith (c4 c5 c6 rest : ℝ) : ℝ :=
  1 + MuonDecay.deltaQWith MuonDecay.threeLoop c4 c5 c6 rest / MuonDecay.phaseFactor

/-- The same universality ratio with free orders four to six in the tau series and in the
muon factor. -/
def universalityWith (c4 c5 c6 rest m4 m5 m6 mrest : ℝ) : ℝ :=
  (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 *
    (MassiveWidth.phase rE * tauWFactor + truncate (tauCoeff electronShift) tauAPi 6 +
        tauHigher c4 c5 c6 rest) /
      (MuonDecay.phaseFactor * (muonRadiativeWith m4 m5 m6 mrest * MuonDecay.wFactor))

theorem universalityWith_zero :
    universalityWith 0 0 0 0 0 0 0 0 = universality := by
  unfold universalityWith universality muonRadiativeWith tauHigher
  rw [MuonDecay.radiativeFactor_eq_deltaQ, MuonDecay.deltaQ_eq]
  simp [MuonDecay.deltaQWith]

/-- Certified corrected ratio with free orders four to six and the `1e-12` tail on both sides. -/
theorem universality_true (c4 c5 c6 rest m4 m5 m6 mrest : ℝ)
    (hc4 : |c4| ≤ 1000) (hc5 : |c5| ≤ 1000) (hc6 : |c6| ≤ 1000)
    (hrest : |rest| ≤ 1e-12)
    (hm4 : |m4| ≤ 1000) (hm5 : |m5| ≤ 1000) (hm6 : |m6| ≤ 1000)
    (hmrest : |mrest| ≤ 1e-12) :
    (1.3458e6 : ℝ) < universalityWith c4 c5 c6 rest m4 m5 m6 mrest ∧
      universalityWith c4 c5 c6 rest m4 m5 m6 mrest < 1.3461e6 := by
  have hq := tau_ratio_bounds
  have he := phase_rE_bounds
  have hwτ := tauWFactor_bounds
  have hT := tauSeriesWith_bounds (Δ := electronShift) (by linarith [electronShift_bounds.1]) (by linarith [electronShift_bounds.2])
    hc4 hc5 hc6 hrest
  have hfμ := MuonDecay.phase_bounds
  have hrμ : (0.9958008 : ℝ) < muonRadiativeWith m4 m5 m6 mrest ∧
      muonRadiativeWith m4 m5 m6 mrest < 0.9958028 := by
    unfold muonRadiativeWith
    exact MuonDecay.radiativeFactor_true_bounds_qed MuonDecay.threeLoop m4 m5 m6 mrest
      (by norm_num [MuonDecay.threeLoop]) (by norm_num [MuonDecay.threeLoop])
      hm4 hm5 hm6 hmrest
  have hwμ := MuonDecay.wFactor_bounds
  have hqpos : (0 : ℝ) < ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon := by
    linarith [hq.1]
  have hq5lo : (16.8176 : ℝ) ^ 5 <
      (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 :=
    pow_lt_pow_left₀ hq.1 (by norm_num) (by norm_num)
  have hq5hi : (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 <
      (16.8178 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hq.2 hqpos.le (by norm_num)
  have hNlo : (0.99999933 : ℝ) * 1.00030 + (-0.004284) ≤
      MassiveWidth.phase rE * tauWFactor + truncate (tauCoeff electronShift) tauAPi 6 +
        tauHigher c4 c5 c6 rest := by
    have hP : (0.99999933 : ℝ) * 1.00030 ≤ MassiveWidth.phase rE * tauWFactor :=
      mul_le_mul he.1.le hwτ.1.le (by norm_num) (by linarith)
    linarith [hP, hT.1]
  have hNhi : MassiveWidth.phase rE * tauWFactor + truncate (tauCoeff electronShift) tauAPi 6 +
        tauHigher c4 c5 c6 rest ≤
      (0.99999934 : ℝ) * 1.000305 + (-0.004225) := by
    have hP : MassiveWidth.phase rE * tauWFactor ≤ (0.99999934 : ℝ) * 1.000305 :=
      mul_le_mul he.2.le hwτ.2.le (by linarith) (by norm_num)
    linarith [hP, hT.2]
  have hDlo : (0.99981294 : ℝ) * 0.9958008 * 1.000001074 ≤
      MuonDecay.phaseFactor * (muonRadiativeWith m4 m5 m6 mrest * MuonDecay.wFactor) := by
    have h1 : (0.99981294 : ℝ) * 0.9958008 ≤
        MuonDecay.phaseFactor * muonRadiativeWith m4 m5 m6 mrest :=
      mul_le_mul hfμ.1.le hrμ.1.le (by norm_num) (by linarith)
    have h2 : (0.99981294 : ℝ) * 0.9958008 * 1.000001074 ≤
        (MuonDecay.phaseFactor * muonRadiativeWith m4 m5 m6 mrest) * MuonDecay.wFactor :=
      mul_le_mul h1 hwμ.1.le (by norm_num) (by linarith)
    simpa only [mul_assoc] using h2
  have hDhi : MuonDecay.phaseFactor * (muonRadiativeWith m4 m5 m6 mrest * MuonDecay.wFactor) ≤
      (0.99981296 : ℝ) * 0.9958028 * 1.000001075 := by
    have h1 : MuonDecay.phaseFactor * muonRadiativeWith m4 m5 m6 mrest ≤
        (0.99981296 : ℝ) * 0.9958028 :=
      mul_le_mul hfμ.2.le hrμ.2.le (by linarith) (by norm_num)
    have h2 : (MuonDecay.phaseFactor * muonRadiativeWith m4 m5 m6 mrest) * MuonDecay.wFactor ≤
        (0.99981296 : ℝ) * 0.9958028 * 1.000001075 :=
      mul_le_mul h1 hwμ.2.le (by linarith) (by norm_num)
    simpa only [mul_assoc] using h2
  have hDpos : (0 : ℝ) <
      MuonDecay.phaseFactor * (muonRadiativeWith m4 m5 m6 mrest * MuonDecay.wFactor) := by
    linarith [hDlo, (by norm_num : (0 : ℝ) < 0.99981294 * 0.9958008 * 1.000001074)]
  have hq5nonneg : (0 : ℝ) ≤
      (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 :=
    pow_nonneg hqpos.le 5
  have hNlononneg : (0 : ℝ) ≤ (0.99999933 : ℝ) * 1.00030 + (-0.004284) := by norm_num
  have hqNlo : (16.8176 : ℝ) ^ 5 * ((0.99999933 : ℝ) * 1.00030 + (-0.004284)) ≤
      (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 *
        (MassiveWidth.phase rE * tauWFactor + truncate (tauCoeff electronShift) tauAPi 6 +
          tauHigher c4 c5 c6 rest) :=
    mul_le_mul hq5lo.le hNlo hNlononneg hq5nonneg
  have hqNhi : (ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 *
        (MassiveWidth.phase rE * tauWFactor + truncate (tauCoeff electronShift) tauAPi 6 +
          tauHigher c4 c5 c6 rest) ≤
      (16.8178 : ℝ) ^ 5 * ((0.99999934 : ℝ) * 1.000305 + (-0.004225)) :=
    mul_le_mul hq5hi.le hNhi (by linarith [hNlo]) (by norm_num)
  unfold universalityWith
  constructor
  · rw [lt_div_iff₀ hDpos]
    nlinarith [hqNlo, hDlo, (by norm_num : (1.3458e6 : ℝ) *
      (0.99981294 * 0.9958008 * 1.000001074) <
        (16.8176 : ℝ) ^ 5 * ((0.99999933 : ℝ) * 1.00030 + (-0.004284)))]
  · rw [div_lt_iff₀ hDpos]
    nlinarith [hqNhi, hDlo, (by norm_num : (16.8178 : ℝ) ^ 5 *
      ((0.99999934 : ℝ) * 1.000305 + (-0.004225)) <
        (1.3461e6 : ℝ) * (0.99981294 * 0.9958008 * 1.000001074))]

/-- Certified corrected ratio. -/
theorem universality_bounds : (1.3458e6 : ℝ) < universality ∧ universality < 1.3461e6 := by
  have h := universality_true 0 0 0 0 0 0 0 0
    (by norm_num : |(0 : ℝ)| ≤ 1000) (by norm_num : |(0 : ℝ)| ≤ 1000)
    (by norm_num : |(0 : ℝ)| ≤ 1000) (by norm_num : |(0 : ℝ)| ≤ 1e-12)
    (by norm_num : |(0 : ℝ)| ≤ 1000) (by norm_num : |(0 : ℝ)| ≤ 1000)
    (by norm_num : |(0 : ℝ)| ≤ 1000) (by norm_num : |(0 : ℝ)| ≤ 1e-12)
  rwa [universalityWith_zero] at h

/-! ## Daughter-dependent factors (T1-T3)

Each daughter `d` has its own W factor `Φ_d` (`WPropagator.w_interval` at `ε_τ = m_τ²/M_W²`, with the
daughter's first moment and longitudinal term) and its own one-loop function
`g(x_d) = 25/4 − π² + Δ_d` (the massive-daughter one-loop inclusive integral). The width is
`Γ_d ∝ f(x_d) Φ_d + (α_τ/2π) g(x_d) + f(x_d) h_d`, with `h_d` the higher orders. -/

/-- `ε_τ = m_τ²/M_W²` (E8 `M_W`). -/
def tauEps : ℝ :=
  (ParticleConstants.RowTemplate.tau * E8Constants.ElectroweakBounds.electronGeV) ^ 2 /
    E8Constants.GaugeSpectrum.wMassSquared E8Substrate.causalCoupling
      E8Constants.ElectroweakBounds.electronGeV

theorem tauWFactor_eq : tauWFactor = 1 + 3 / 5 * tauEps := by
  unfold tauWFactor WPropagator.firstOrder tauEps
  ring

theorem tauEps_bounds : (5e-4 : ℝ) < tauEps ∧ tauEps < 5.0834e-4 := by
  have h := tauWFactor_bounds
  rw [tauWFactor_eq] at h
  constructor <;> linarith [h.1, h.2]

/-- Generic W-factor bound for a normalized muon daughter spectrum. -/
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

/-- The ratio bound on plain reals, with the common two-loop term `B2` and the three-loop
coefficient `X3` in `[-19.9, -16.7]`. -/
theorem ratio_bounds (fm fe A Xm Xe Φm Φe Hm He B2 X3 : ℝ)
    (fm1 : (0.9724 : ℝ) < fm) (fm2 : fm < 0.97263) (fe1 : (0.99999933 : ℝ) < fe)
    (fe2 : fe < 0.99999934) (A1 : (0.002356 : ℝ) < A) (A2 : A < 0.002366)
    (xm1 : (-1.68 : ℝ) ≤ Xm) (xm2 : Xm ≤ -1.655)
    (xe1 : (-1.8099 : ℝ) ≤ Xe) (xe2 : Xe ≤ -1.8097)
    (hΦm : (1.0003 : ℝ) ≤ Φm ∧ Φm ≤ 1.0003163) (hΦe : (1.000298 : ℝ) ≤ Φe ∧ Φe ≤ 1.0003092)
    (hB2lo : (3.742e-5 : ℝ) ≤ B2) (hB2hi : B2 ≤ 3.776e-5)
    (hX3lo : (-19.9 : ℝ) ≤ X3) (hX3hi : X3 ≤ (-16.7 : ℝ))
    (hHm : |Hm| ≤ 1e-7) (hHe : |He| ≤ 1e-7) :
    (0.9725 : ℝ) < (fm * Φm + A * Xm + B2 + X3 * A ^ 3 + Hm) /
        (fe * Φe + A * Xe + B2 + X3 * A ^ 3 + He) ∧
      (fm * Φm + A * Xm + B2 + X3 * A ^ 3 + Hm) /
        (fe * Φe + A * Xe + B2 + X3 * A ^ 3 + He) < 0.9730 := by
  have hApos : (0 : ℝ) < A := by linarith
  have hA3hi : A ^ 3 ≤ (0.002366 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hApos.le A2.le 3
  have hA3lo : (0.002356 : ℝ) ^ 3 ≤ A ^ 3 :=
    pow_le_pow_left₀ (by norm_num) A1.le 3
  have hX3lo' : (-19.9 : ℝ) * (0.002366 : ℝ) ^ 3 ≤ X3 * A ^ 3 := by
    have h1 : (-19.9 : ℝ) * A ^ 3 ≤ X3 * A ^ 3 :=
      mul_le_mul_of_nonneg_right hX3lo (pow_nonneg hApos.le 3)
    have h2 : (-19.9 : ℝ) * (0.002366 : ℝ) ^ 3 ≤ (-19.9 : ℝ) * A ^ 3 := by
      nlinarith [hA3hi]
    linarith
  have hX3hiR : X3 ≤ (-16.7 : ℝ) := by linarith [hX3hi]
  have hX3hi' : X3 * A ^ 3 ≤ (-16.7 : ℝ) * (0.002356 : ℝ) ^ 3 := by
    have h1 : X3 * A ^ 3 ≤ (-16.7 : ℝ) * A ^ 3 :=
      mul_le_mul_of_nonneg_right hX3hiR (pow_nonneg hApos.le 3)
    have h2 : (-16.7 : ℝ) * A ^ 3 ≤ (-16.7 : ℝ) * (0.002356 : ℝ) ^ 3 := by
      nlinarith [hA3lo]
    linarith
  have C3lo : (-2.70e-7 : ℝ) ≤ X3 * A ^ 3 := by
    have h : (-2.70e-7 : ℝ) < (-19.9 : ℝ) * (0.002366 : ℝ) ^ 3 := by norm_num
    linarith
  have C3hi : X3 * A ^ 3 ≤ (-2.10e-7 : ℝ) := by
    have h : (-16.7 : ℝ) * (0.002356 : ℝ) ^ 3 < (-2.10e-7 : ℝ) := by norm_num
    linarith
  have P1l : (0.9724 : ℝ) * 1.0003 ≤ fm * Φm := mul_le_mul fm1.le hΦm.1 (by norm_num) (by linarith)
  have P1u : fm * Φm ≤ (0.97263 : ℝ) * 1.0003163 :=
    mul_le_mul fm2.le hΦm.2 (by linarith) (by norm_num)
  have hXmnp : Xm ≤ 0 := by linarith
  have P2l : (0.002366 : ℝ) * (-1.68) ≤ A * Xm := by
    have h1' : Xm * (0.002366 : ℝ) ≤ Xm * A :=
      mul_le_mul_of_nonpos_left A2.le hXmnp
    have h1 : (0.002366 : ℝ) * Xm ≤ A * Xm := by simpa [mul_comm] using h1'
    have h2 : (0.002366 : ℝ) * (-1.68) ≤ (0.002366 : ℝ) * Xm :=
      mul_le_mul_of_nonneg_left xm1 (by norm_num)
    linarith
  have P2u : A * Xm ≤ (0.002356 : ℝ) * (-1.655) := by
    have h1' : Xm * A ≤ Xm * (0.002356 : ℝ) :=
      mul_le_mul_of_nonpos_left A1.le hXmnp
    have h1 : A * Xm ≤ (0.002356 : ℝ) * Xm := by simpa [mul_comm] using h1'
    have h2 : (0.002356 : ℝ) * Xm ≤ (0.002356 : ℝ) * (-1.655) :=
      mul_le_mul_of_nonneg_left xm2 (by norm_num)
    linarith
  have P3l : (-1e-7 : ℝ) ≤ Hm := (abs_le.mp hHm).1
  have P3u : Hm ≤ (1e-7 : ℝ) := (abs_le.mp hHm).2
  have Q1l : (0.99999933 : ℝ) * 1.000298 ≤ fe * Φe :=
    mul_le_mul fe1.le hΦe.1 (by norm_num) (by linarith)
  have Q1u : fe * Φe ≤ (0.99999934 : ℝ) * 1.0003092 :=
    mul_le_mul fe2.le hΦe.2 (by linarith) (by norm_num)
  have hXenp : Xe ≤ 0 := by linarith
  have Q2l : (0.002366 : ℝ) * (-1.8099) ≤ A * Xe := by
    have h1' : Xe * (0.002366 : ℝ) ≤ Xe * A :=
      mul_le_mul_of_nonpos_left A2.le hXenp
    have h1 : (0.002366 : ℝ) * Xe ≤ A * Xe := by simpa [mul_comm] using h1'
    have h2 : (0.002366 : ℝ) * (-1.8099) ≤ (0.002366 : ℝ) * Xe :=
      mul_le_mul_of_nonneg_left xe1 (by norm_num)
    linarith
  have Q2u : A * Xe ≤ (0.002356 : ℝ) * (-1.8097) := by
    have h1' : Xe * A ≤ Xe * (0.002356 : ℝ) :=
      mul_le_mul_of_nonpos_left A1.le hXenp
    have h1 : A * Xe ≤ (0.002356 : ℝ) * Xe := by simpa [mul_comm] using h1'
    have h2 : (0.002356 : ℝ) * Xe ≤ (0.002356 : ℝ) * (-1.8097) :=
      mul_le_mul_of_nonneg_left xe2 (by norm_num)
    linarith
  have Q3l : (-1e-7 : ℝ) ≤ He := (abs_le.mp hHe).1
  have Q3u : He ≤ (1e-7 : ℝ) := (abs_le.mp hHe).2
  have hD : 0 < fe * Φe + A * Xe + B2 + X3 * A ^ 3 + He := by linarith
  constructor
  · rw [lt_div_iff₀ hD]; linarith
  · rw [div_lt_iff₀ hD]; linarith

/-- **T3, `B_μ/B_e` with the daughter-dependent loop series.** For W factors in the T1 intervals,
the massive-daughter one-loop shifts `Δ_μ ∈ [0.26, 0.30]`, `Δ_e ∈ [0, 1e-4]` (T2), free orders
four to six with `|c_n| ≤ 1000` and tails below `1e-12`, and the common two- and three-loop terms,
the ratio lies in `(0.9725, 0.9730)`. -/
theorem muOverE_true (Φm Φe Δm Δe
    m4 m5 m6 e4 e5 e6 restm reste : ℝ)
    (hΦm : (1.0003 : ℝ) ≤ Φm ∧ Φm ≤ 1.0003163) (hΦe : (1.000298 : ℝ) ≤ Φe ∧ Φe ≤ 1.0003092)
    (hΔm : (0.26 : ℝ) ≤ Δm ∧ Δm ≤ 0.30) (hΔe : (0 : ℝ) ≤ Δe ∧ Δe ≤ 1e-4)
    (hm4 : |m4| ≤ 1000) (hm5 : |m5| ≤ 1000) (hm6 : |m6| ≤ 1000)
    (he4 : |e4| ≤ 1000) (he5 : |e5| ≤ 1000) (he6 : |e6| ≤ 1000)
    (hrestm : |restm| ≤ 1e-12) (hreste : |reste| ≤ 1e-12) :
    (0.9725 : ℝ) <
        (MassiveWidth.phase rMu * Φm + truncate (tauCoeff Δm) tauAPi 6 +
            tauHigher m4 m5 m6 restm) /
          (MassiveWidth.phase rE * Φe + truncate (tauCoeff Δe) tauAPi 6 +
            tauHigher e4 e5 e6 reste) ∧
      (MassiveWidth.phase rMu * Φm + truncate (tauCoeff Δm) tauAPi 6 +
            tauHigher m4 m5 m6 restm) /
          (MassiveWidth.phase rE * Φe + truncate (tauCoeff Δe) tauAPi 6 +
            tauHigher e4 e5 e6 reste) < 0.9730 := by
  obtain ⟨fm1, fm2⟩ := phase_rMu_bounds
  obtain ⟨fe1, fe2⟩ := phase_rE_bounds
  obtain ⟨a1, a2⟩ := tauAPi_bounds
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have hApos : (0 : ℝ) < tauAPi := by linarith [a1]
  have hA2lo : (0.002356 : ℝ) ^ 2 ≤ tauAPi ^ 2 :=
    pow_le_pow_left₀ (by norm_num) a1.le 2
  have hA2hi : tauAPi ^ 2 < (0.002366 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ a2 (by linarith [a1]) (by norm_num)
  have hB2lo : (3.742e-5 : ℝ) ≤ MuonDecay.twoLoop * tauAPi ^ 2 := by
    unfold MuonDecay.twoLoop
    nlinarith [hA2lo]
  have hB2hi : MuonDecay.twoLoop * tauAPi ^ 2 ≤ (3.776e-5 : ℝ) := by
    unfold MuonDecay.twoLoop
    nlinarith [hA2hi]
  have hX3lo : (-19.9 : ℝ) ≤ MuonDecay.threeLoop := by
    unfold MuonDecay.threeLoop; norm_num
  have hX3hi : MuonDecay.threeLoop ≤ (-16.7 : ℝ) := by
    unfold MuonDecay.threeLoop; norm_num
  have hHm : |tauHigher m4 m5 m6 restm| ≤ 1e-7 :=
    tauHigher_bounds m4 m5 m6 restm hm4 hm5 hm6 hrestm
  have hHe : |tauHigher e4 e5 e6 reste| ≤ 1e-7 :=
    tauHigher_bounds e4 e5 e6 reste he4 he5 he6 hreste
  have hM := tauCoeff_truncate_eq (Δ := Δm)
  have hE := tauCoeff_truncate_eq (Δ := Δe)
  rw [hM, hE]
  simpa only [add_assoc] using
    (ratio_bounds _ _ _ ((25 / 8 - Real.pi ^ 2 / 2) + Δm / 2)
      ((25 / 8 - Real.pi ^ 2 / 2) + Δe / 2) Φm Φe
      (tauHigher m4 m5 m6 restm) (tauHigher e4 e5 e6 reste) _ MuonDecay.threeLoop
      fm1 fm2 fe1 fe2 a1 a2
      (by nlinarith [hΔm.1, hp1, hp2]) (by nlinarith [hΔm.2, hp1, hp2])
      (by nlinarith [hΔe.1, hp1, hp2]) (by nlinarith [hΔe.2, hp1, hp2])
      hΦm hΦe hB2lo hB2hi hX3lo hX3hi hHm hHe)

/-- Normalized transfer moments. The longitudinal correction is retained
on the muon branch of the ratio, as in the original truncation. -/
def muonMoment : ℝ := DaughterMoments.moment rMu
def electronMoment : ℝ := DaughterMoments.moment rE
def longitudinalLoss : ℝ := DaughterMoments.loss rMu tauEps

theorem muonMoment_bounds : 0.305 < muonMoment ∧ muonMoment < 0.308 :=
  DaughterMoments.moment_bounds _ _ _ _ _ _ rMu_bounds (by norm_num) (by norm_num)
    phase_rMu_bounds (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith [log_rMu_bounds.1], by linarith [log_rMu_bounds.2]⟩ (by norm_num) (by norm_num)

theorem electronMoment_bounds : 0.299 < electronMoment ∧ electronMoment < 0.301 :=
  DaughterMoments.moment_bounds _ _ _ _ _ _ rE_bounds (by norm_num) (by norm_num)
    phase_rE_bounds (by norm_num) (by norm_num) (by norm_num)
    ⟨log_rE_bounds.1, by linarith [log_rE_bounds.2]⟩ (by norm_num) (by norm_num)

theorem longitudinalLoss_bounds : 3.2e-6 < longitudinalLoss ∧ longitudinalLoss < 3.5e-6 :=
  DaughterMoments.loss_bounds rMu_bounds tauEps_bounds phase_rMu_bounds

/-- Corrected ratio with the massive first transverse moments. -/
def muOverECorrected : ℝ :=
  (MassiveWidth.phase rMu * (1 + 2 * tauEps * muonMoment - longitudinalLoss) +
      truncate (tauCoeff muonShift) tauAPi 6) /
    (MassiveWidth.phase rE * (1 + 2 * tauEps * electronMoment) +
      truncate (tauCoeff electronShift) tauAPi 6)

/-- **`B_μ/B_e` = 0.9725-0.9730**. -/
theorem muOverECorrected_bounds : (0.9725 : ℝ) < muOverECorrected ∧ muOverECorrected < 0.9730 := by
  obtain ⟨e1, e2⟩ := tauEps_bounds
  obtain ⟨m1,m2⟩ := muonMoment_bounds
  obtain ⟨a1,a2⟩ := electronMoment_bounds
  obtain ⟨b1,b2⟩ := longitudinalLoss_bounds
  have h := muOverE_true (1 + 2 * tauEps * muonMoment - longitudinalLoss)
    (1 + 2 * tauEps * electronMoment) muonShift electronShift 0 0 0 0 0 0 0 0
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    ⟨by linarith [muonShift_bounds.1], by linarith [muonShift_bounds.2]⟩
    ⟨by linarith [electronShift_bounds.1], by linarith [electronShift_bounds.2]⟩
    (by norm_num : |(0 : ℝ)| ≤ 1000) (by norm_num : |(0 : ℝ)| ≤ 1000)
    (by norm_num : |(0 : ℝ)| ≤ 1000) (by norm_num : |(0 : ℝ)| ≤ 1000)
    (by norm_num : |(0 : ℝ)| ≤ 1000) (by norm_num : |(0 : ℝ)| ≤ 1000)
    (by norm_num : |(0 : ℝ)| ≤ 1e-12) (by norm_num : |(0 : ℝ)| ≤ 1e-12)
  simpa [muOverECorrected, tauHigher] using h

/-- A common nonzero parent factor cancels from the two tau daughter channels. -/
theorem common_parent_cancels (f : ℝ) (hf : f ≠ 0) :
    (MassiveWidth.phase rMu * f) / (MassiveWidth.phase rE * f) = muOverE := by
  rw [mul_div_mul_right _ _ hf]
  rfl

end ParticleTransitions.TauLeptonic
