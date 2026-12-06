import PMElementaryParticlesDecay.MuonDecay
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The tau's leptonic widths on the Tier Ladder rows

Step 2 of the decay plan (TODO). The same contact width as the muon (`MuonDecay`), at the
tau row: `Gamma(tau -> l nu nubar) = G_F^2 m_tau^5 f(r_l) / (192 pi^3)` with `r_l = (m_l/m_tau)^2`.
Two comparisons need no radiative factor at leading order, because it is common to the widths
compared (`DecayPremises.Factor.radiative` stays open):

* `muOverE`: `Gamma(tau -> mu)/Gamma(tau -> e) = f(r_mu)/f(r_e)`, the phase factors alone
  (`muOverE_bounds`: 0.9724-0.9727; PDG 2024 B_mu/B_e = 0.9762(28)).
* `universality`: `Gamma(tau -> e)/Gamma(mu -> e) = (m_tau/m_mu)^5 f(r_e,tau)/f(r_e,mu)`, `G_F`
  cancels (`universality_bounds`: 1.3455e6-1.3457e6; measured tau_mu B_e / tau_tau = 1.3486(38)e6).

The W propagator and the running of the radiative factor between the two masses are further
`model` factors (`DecayPremises`); each moves these ratios by a few 1e-4.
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
def universality : ℝ :=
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
theorem universality_bounds : (1.3455e6 : ℝ) < universality ∧ universality < 1.3457e6 := by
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
  unfold universality
  constructor
  · rw [lt_div_iff₀ hfpos]
    calc (1.3455e6 : ℝ) * MuonDecay.phaseFactor < 1.3455e6 * 0.99981296 := by nlinarith [hf.2]
      _ < (16.8176 : ℝ) ^ 5 * 0.99999933 := by norm_num
      _ < _ := hNlo
  · rw [div_lt_iff₀ hfpos]
    calc _ < (16.8178 : ℝ) ^ 5 * 0.99999934 := hNhi
      _ < 1.3457e6 * 0.99981294 := by norm_num
      _ < (1.3457e6 : ℝ) * MuonDecay.phaseFactor := by nlinarith [hf.1]

end PMElementaryParticlesDecay.TauLeptonic
