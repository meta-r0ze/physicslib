import PMFermionConstants.RowTemplate
import PMElementaryParticlesDecay.DecayPremises
import PMElementaryParticlesDecay.MuonRate
import PMElementaryParticlesDecay.MassiveWidth
import PMElementaryParticles.PhysicalUnits
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The muon decay on the Tier Ladder rows

Step 1 of the decay plan (TODO). The width is assembled only from factors the decay
registry (`DecayPremises`) lists, each with its premises:

* `G_F` from the reference (`DecayPremises.Factor.fermi`), in electron units;
* the parent mass, the canonical muon row (`PMFermionConstants.Values.muon`, `.masses`);
* `192 pi^3` from the contact amplitude, the pair average and the measure (`MuonRate.muon_rate`,
  `.amplitude`, `.measure`);
* the electron's phase factor `f(r)`, `r = (m_e/m_mu)^2 = 1/muon^2` (`MassiveWidth.phase`,
  `.massivePhase`).

`width = G_F^2 m^5 f(r) / (192 pi^3)` (`width_eq_integral`: the massless-pair integral times `f`).
`treeLifetimeSeconds = electronTime / width` reads it in seconds with the measured `m_e` and `hbar c`
(a unit conversion, not an input of the width): `2.18775-2.18776 us`, `0.42%` below MuLan.

**The one-loop radiative factor.** `radiativeFactor = 1 - (alpha/2pi)(pi^2 - 25/4)` with the
canonical `alpha` (`PMConstants.Values.alpha`). The number `pi^2 - 25/4` is `int_0^1 F1` over the
neutrino-pair mass (`RadiativeFactor`); the substrate's one-loop integrand is the continuum's up to
`O(a^2)` (`PMAction.SpinorVertex`, `LeadingLog`, `FiniteKernel`), and
`tools/radiative_f1_from_integrands.py` rebuilds `F1(y)` from those integrands alone (vertex,
self-energies and real photon, photon-mass regulator) to `5e-4` at `y = 0.05, 0.3, 0.7`. The Lean
proof of `int F1 = pi^2 - 25/4` is still open (decay TODO, step c).
`muonLifetimeSeconds = treeLifetimeSeconds / radiativeFactor = 2.196987-2.196997 us`
(`muonLifetimeSeconds_bounds`), against MuLan `2.1969811(22) us` (+5 sigma). Not included: the
terms beyond one loop with `alpha` at zero momentum. Those are the photon's running to the muon mass
in the one-loop term (about `-3.5e-5` on the width), the two-loop `6.743 (alpha/pi)^2` (about
`+3.6e-5`), and the W propagator `(3/5) m^2/M_W^2` (`+1.0e-6`). Net about `+5e-6` on the width,
`-0.011 ns` on the lifetime: with Standard Model inputs the same chain gives `2.196982 us`.
-/

noncomputable section
namespace PMElementaryParticlesDecay.MuonDecay
open PMElementaryParticles

/-- `r = (m_e/m_mu)^2` at the canonical muon row. -/
def r : ℝ := 1 / PMFermionConstants.RowTemplate.muon ^ 2

/-- The electron's phase factor. -/
def phaseFactor : ℝ := MassiveWidth.phase r

/-- Muon width in electron units: tree contact width with the massive electron. -/
def width : ℝ :=
  (PMConstants.Values.fermi 1) ^ 2 * PMFermionConstants.RowTemplate.muon ^ 5 / (192 * Real.pi ^ 3) * phaseFactor

/-- Muon lifetime in seconds (measured `m_e`, `hbar c` convert the unit). -/
def treeLifetimeSeconds : ℝ := PhysicalUnits.electronTime / width

theorem width_eq_integral :
    width = (∫ E in (0 : ℝ)..(PMFermionConstants.RowTemplate.muon / 2),
      MuonRate.rate (PMConstants.Values.fermi 1) PMFermionConstants.RowTemplate.muon E) * phaseFactor := by
  unfold width
  rw [MuonRate.muon_rate]

theorem r_bounds : (2.339010665e-5 : ℝ) < r ∧ r < (2.339010668e-5 : ℝ) := by
  have hm := PMFermionConstants.RowTemplate.muon_value
  have hpos : (0 : ℝ) < PMFermionConstants.RowTemplate.muon := by linarith [hm.1]
  have h2lo : (206.7682722 : ℝ) ^ 2 < PMFermionConstants.RowTemplate.muon ^ 2 :=
    pow_lt_pow_left₀ hm.1 (by norm_num) (by norm_num)
  have h2hi : PMFermionConstants.RowTemplate.muon ^ 2 < (206.7682723 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hm.2 hpos.le (by norm_num)
  have hsq : 0 < PMFermionConstants.RowTemplate.muon ^ 2 := by positivity
  unfold r
  constructor
  · rw [lt_div_iff₀ hsq]; nlinarith
  · rw [div_lt_iff₀ hsq]; nlinarith

theorem log_r_lower : (-11 : ℝ) < Real.log r := by
  have hr := r_bounds
  have he : Real.exp (-11) < r := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h11 : Real.exp (-11) = 1 / Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul, Real.exp_neg]; norm_num
    rw [h11]
    have hp : (2.7182818283 : ℝ) ^ 11 < Real.exp 1 ^ 11 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < Real.exp 1 ^ 11 := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith [hr.1]
  have := Real.log_lt_log (Real.exp_pos _) he
  rwa [Real.log_exp] at this

theorem log_r_upper : Real.log r < -10 := by
  have hr := r_bounds
  have hrpos : 0 < r := by linarith [hr.1]
  have he : r < Real.exp (-10) := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h10 : Real.exp (-10) = 1 / Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul, Real.exp_neg]; norm_num
    rw [h10]
    have hp : Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hpos : (0 : ℝ) < Real.exp 1 ^ 10 := by positivity
    rw [lt_div_iff₀ hpos]
    nlinarith [hr.2]
  have := Real.log_lt_log hrpos he
  rwa [Real.log_exp] at this

theorem phase_bounds : (0.99981294 : ℝ) < phaseFactor ∧ phaseFactor < 0.99981296 := by
  have hr := r_bounds
  have hrpos : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := by linarith [hr.2]
  have hlog_neg : Real.log r < 0 := Real.log_neg hrpos hr1
  have hlog := log_r_lower
  have hr2 : 0 < r ^ 2 := by positivity
  have hlog2 := log_r_upper
  have t1 : 120 * r ^ 2 < -12 * r ^ 2 * Real.log r := by nlinarith
  have r2l : (5.47e-10 : ℝ) < r ^ 2 := by
    nlinarith [pow_lt_pow_left₀ hr.1 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)]
  have t2 : -12 * r ^ 2 * Real.log r < 132 * r ^ 2 := by nlinarith
  have r3 : 0 < r ^ 3 := by positivity
  have r4 : 0 < r ^ 4 := by positivity
  have r3u : r ^ 3 < (1e-13 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (3 : ℕ) ≠ 0)]
  have r4u : r ^ 4 < (1e-17 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (4 : ℕ) ≠ 0)]
  have r2u : r ^ 2 < (5.48e-10 : ℝ) := by
    nlinarith [pow_lt_pow_left₀ hr.2 hrpos.le (by norm_num : (2 : ℕ) ≠ 0)]
  unfold phaseFactor MassiveWidth.phase
  constructor <;> nlinarith [hr.1, hr.2]

/-- **The muon lifetime without the radiative factor**: `2.18775-2.18776 us`. -/
theorem treeLifetimeSeconds_bounds :
    (2.187752e-6 : ℝ) < treeLifetimeSeconds ∧ treeLifetimeSeconds < 2.187761e-6 := by
  have hf := SharedUnits.fermiME_tight
  have hm := PMFermionConstants.RowTemplate.muon_value
  have hph := phase_bounds
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have he := PhysicalUnits.electronTime_tight
  have hmpos : (0 : ℝ) < PMFermionConstants.RowTemplate.muon := by linarith [hm.1]
  have hfpos : (0 : ℝ) < PMConstants.Values.fermi 1 := by linarith [hf.1]
  have hppos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hphpos : (0 : ℝ) < phaseFactor := by linarith [hph.1]
  have hG2lo : (3.0456453e-12 : ℝ) ^ 2 < (PMConstants.Values.fermi 1) ^ 2 :=
    pow_lt_pow_left₀ hf.1 (by norm_num) (by norm_num)
  have hG2hi : (PMConstants.Values.fermi 1) ^ 2 < (3.0456507e-12 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hf.2 hfpos.le (by norm_num)
  have hm5lo : (206.7682722 : ℝ) ^ 5 < PMFermionConstants.RowTemplate.muon ^ 5 :=
    pow_lt_pow_left₀ hm.1 (by norm_num) (by norm_num)
  have hm5hi : PMFermionConstants.RowTemplate.muon ^ 5 < (206.7682723 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hm.2 hmpos.le (by norm_num)
  have hp3lo : (3.14159265358979 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hp1 (by norm_num) (by norm_num)
  have hp3hi : Real.pi ^ 3 < (3.14159265358980 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hp2 hppos.le (by norm_num)
  set N := (PMConstants.Values.fermi 1) ^ 2 * PMFermionConstants.RowTemplate.muon ^ 5 * phaseFactor with hN
  have hNpos : 0 < N := mul_pos (mul_pos (pow_pos hfpos 2) (pow_pos hmpos 5)) hphpos
  have hNlo : (3.0456453e-12 : ℝ) ^ 2 * (206.7682722 : ℝ) ^ 5 * 0.99981294 < N :=
    mul_lt_mul'' (mul_lt_mul'' hG2lo hm5lo (by norm_num) (by norm_num)) hph.1 (by norm_num)
      (by norm_num)
  have hNhi : N < (3.0456507e-12 : ℝ) ^ 2 * (206.7682723 : ℝ) ^ 5 * 0.99981296 :=
    mul_lt_mul'' (mul_lt_mul'' hG2hi hm5hi (by positivity) (pow_pos hmpos 5).le) hph.2
      (mul_pos (pow_pos hfpos 2) (pow_pos hmpos 5)).le hphpos.le
  have hτ : treeLifetimeSeconds = 192 * Real.pi ^ 3 / N * PhysicalUnits.electronTime := by
    unfold treeLifetimeSeconds width
    rw [hN]
    have h1 : (PMConstants.Values.fermi 1) ^ 2 ≠ 0 := (pow_pos hfpos 2).ne'
    have h2 : PMFermionConstants.RowTemplate.muon ^ 5 ≠ 0 := (pow_pos hmpos 5).ne'
    have h3 : phaseFactor ≠ 0 := hphpos.ne'
    have h4 : Real.pi ^ 3 ≠ 0 := (pow_pos hppos 3).ne'
    field_simp
  have hXlo : 192 * (3.14159265358979 : ℝ) ^ 3 /
      ((3.0456507e-12 : ℝ) ^ 2 * (206.7682723 : ℝ) ^ 5 * 0.99981296) < 192 * Real.pi ^ 3 / N := by
    rw [div_lt_div_iff₀ (by norm_num) hNpos]
    have := mul_lt_mul'' hp3lo hNhi (by norm_num) hNpos.le
    linarith
  have hXhi : 192 * Real.pi ^ 3 / N <
      192 * (3.14159265358980 : ℝ) ^ 3 /
        ((3.0456453e-12 : ℝ) ^ 2 * (206.7682722 : ℝ) ^ 5 * 0.99981294) := by
    rw [div_lt_div_iff₀ hNpos (by norm_num)]
    have := mul_lt_mul'' hp3hi hNlo (pow_pos hppos 3).le (by norm_num)
    linarith
  have hXpos : (0 : ℝ) < 192 * Real.pi ^ 3 / N := div_pos (by positivity) hNpos
  rw [hτ]
  constructor
  · calc (2.187752e-6 : ℝ)
        < 192 * (3.14159265358979 : ℝ) ^ 3 /
            ((3.0456507e-12 : ℝ) ^ 2 * (206.7682723 : ℝ) ^ 5 * 0.99981296) * 1.28808866e-21 := by
          norm_num
      _ < _ := mul_lt_mul'' hXlo he.1 (by norm_num) (by norm_num)
  · calc _ < 192 * (3.14159265358980 : ℝ) ^ 3 /
            ((3.0456453e-12 : ℝ) ^ 2 * (206.7682722 : ℝ) ^ 5 * 0.99981294) * 1.28808867e-21 :=
          mul_lt_mul'' hXhi he.2 hXpos.le (lt_trans (by norm_num) he.1).le
      _ < (2.187761e-6 : ℝ) := by norm_num

/-- **The one-loop radiative factor** `1 - (alpha/2pi)(pi^2 - 25/4)`, canonical `alpha`. -/
def radiativeFactor : ℝ :=
  1 - PMConstants.Values.alpha / (2 * Real.pi) * (Real.pi ^ 2 - 25 / 4)

theorem radiativeFactor_bounds :
    (0.9957961562 : ℝ) < radiativeFactor ∧ radiativeFactor < 0.9957961563 := by
  have ha1 : (0.007297352562 : ℝ) < PMConstants.Values.alpha := PMConstants.Values.alpha_bounds.1
  have ha2 : PMConstants.Values.alpha < (0.007297352563 : ℝ) := PMConstants.Values.alpha_bounds.2
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have hppos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hP1 : (3.14159265358979 : ℝ) ^ 2 - 25 / 4 < Real.pi ^ 2 - 25 / 4 := by nlinarith
  have hP2 : Real.pi ^ 2 - 25 / 4 < (3.14159265358980 : ℝ) ^ 2 - 25 / 4 := by nlinarith
  have hlo : (0.007297352562 : ℝ) * ((3.14159265358979 : ℝ) ^ 2 - 25 / 4) <
      PMConstants.Values.alpha * (Real.pi ^ 2 - 25 / 4) :=
    mul_lt_mul'' ha1 hP1 (by norm_num) (by norm_num)
  have hhi : PMConstants.Values.alpha * (Real.pi ^ 2 - 25 / 4) <
      (0.007297352563 : ℝ) * ((3.14159265358980 : ℝ) ^ 2 - 25 / 4) :=
    mul_lt_mul'' ha2 hP2 (by linarith) (by nlinarith)
  have e : PMConstants.Values.alpha / (2 * Real.pi) * (Real.pi ^ 2 - 25 / 4) =
      PMConstants.Values.alpha * (Real.pi ^ 2 - 25 / 4) / (2 * Real.pi) := by ring
  have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
  norm_num at hlo hhi
  have t1 : (0.0042038437 : ℝ) < PMConstants.Values.alpha / (2 * Real.pi) * (Real.pi ^ 2 - 25 / 4) := by
    rw [e, lt_div_iff₀ h2p]; nlinarith
  have t2 : PMConstants.Values.alpha / (2 * Real.pi) * (Real.pi ^ 2 - 25 / 4) < (0.0042038438 : ℝ) := by
    rw [e, div_lt_iff₀ h2p]; nlinarith
  unfold radiativeFactor
  constructor <;> linarith

/-- **The muon lifetime with the one-loop radiative factor.** -/
def muonLifetimeSeconds : ℝ := treeLifetimeSeconds / radiativeFactor

/-- `2.196987-2.196997 us`, against MuLan `2.1969811(22) us`. -/
theorem muonLifetimeSeconds_bounds :
    (2.196987e-6 : ℝ) < muonLifetimeSeconds ∧ muonLifetimeSeconds < 2.196997e-6 := by
  obtain ⟨hq1, hq2⟩ := radiativeFactor_bounds
  obtain ⟨ht1, ht2⟩ := treeLifetimeSeconds_bounds
  have hq : (0 : ℝ) < radiativeFactor := by linarith
  unfold muonLifetimeSeconds
  constructor
  · rw [lt_div_iff₀ hq]; nlinarith
  · rw [div_lt_iff₀ hq]; nlinarith

end PMElementaryParticlesDecay.MuonDecay
