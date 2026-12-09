import PMFermionConstants.RowTemplate
import PMElementaryParticlesDecay.DecayPremises
import PMElementaryParticlesDecay.DecayLaw
import PMSubstrate.ClockScale
import PMElementaryParticlesDecay.MuonRate
import PMElementaryParticlesDecay.MassiveWidth
import PMElementaryParticles.PhysicalUnits
import PMElementaryParticlesDecay.WPropagator
import PMElementaryParticlesDecay.RadiativeDiagrams
import PMConstants.ElectroweakBounds
import PMAction.RunningCoefficients
import PMAction.LoopSeries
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

**The radiative and W factors** (section below). The width is `Γ₀ (f(r) + Δq)`, with
`Δq` the loop series through six loops: the massive-electron one-loop term, the two-loop term and
the three-loop coefficient `X₃ = −15.3`; orders four to six are bounded in the true-value theorem.
The W factor is `WPropagator`'s (`w_application`). The substrate's rate is the continuum's (the
bridge, Decay OVERVIEW); the values of the continuum integrals are mathematics (`DecayPremises`).
`muonLifetimeSeconds = 2.1969723-2.1969825 us` (`muonLifetimeSeconds_bounds`): MuLan `2.1969803(22) us`
and the PDG average `2.1969811(22) us` both lie inside.
-/

noncomputable section
namespace PMElementaryParticlesDecay.MuonDecay
open PMElementaryParticles
open PMAction.LoopSeries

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

/-! ## The radiative factor and the W propagator

`Γ = Γ₀ (f(r) + Δq) w`, `Γ₀ = G_F² m⁵/(192π³)`, in the form of van Ritbergen-Stuart and
MuLan (the corrections add to the phase factor). `Δq = truncate loopCoeff aPiE 6`. The coupling is
`α_e(m_μ)`: `1/α_r = 1/α + (b/2π) ln(m_μ/m_e)` plus the third-order term `α³L/(4π²)` (`aCube`;
vR-S eq. 8).

* `Δq⁽¹⁾ = (α_e/π)(H1 + Δg/2)`: `H1 = 25/8 − π²/2 = −(1/2)∫F1` (`one_loop_coefficient`, from
  `RadiativeFactor.F1_integral`); `Δg = −24 r (ln r + 17/6)` is the electron-mass shift of the
  one-loop function (`massShift`). `−4233.75 ppm`, MuLan's `−4233.7`.
* `b = bContent 0 2 0 = −4/3`: one charged Dirac lepton (`running_coefficient`).
* `Δq⁽²⁾ = H2 (α_e/π)² − 0.4 ppm`: `H2 = 6.743` = electron loops `3.22034` + photonic `3.55877` + muon
  loop `−0.03649` (van Ritbergen-Stuart hep-ph/9812323); the electron-loop part is rebuilt from
  the substrate's one-loop integrand (`tools/radiative_h2_electron_loop.py`), which fixes the scheme
  (no `+1/(6π)`); `−0.4 ppm` is the two-loop electron-mass term (Pak-Czarnecki). `+36.59 ppm`.
* `Δq⁽³⁾ = X3 (α_e/π)³`: `X3 = −15.3 ± 2.3` at the physical `m_e/m_μ` (Fael-Schönwald-Steinhauser,
  arXiv:2011.13654). Orders four to six are model additions in `radiativeFactor_true_bounds`,
  `|c_n| ≤ 1000`; the tail beyond six loops is below `1e-12`.
* `w = 1 + (3/5) m_μ²/M_W²` with the E8 `M_W` (`wFactor`; the true factor is within
  `w_application`'s interval).

Result: `2.1969723-2.1969825 us` (`muonLifetimeSeconds_bounds`), midpoint `2.1969774 us`. Open: the
hadronic two-loop term (`−0.042 (α/π)²`, about `−0.23 ppm`, needs the E8 hadron spectral function)
and a `0.5 ppm` two-loop convention difference against MuLan's `+36.3 ppm` (Decay TODO), plus the
bounded orders four to six. The window is set by the tree factors (G_F and the muon row).
-/

theorem one_loop_coefficient :
    (25 / 8 - Real.pi ^ 2 / 2 : ℝ) = -(1 / 2) * ∫ y in (0 : ℝ)..1, RadiativeFactor.F1 y := by
  rw [RadiativeFactor.F1_integral]; ring

theorem running_coefficient :
    ((PMAction.RunningCoefficients.bContent 0 2 0 : ℚ) : ℝ) / (2 * Real.pi) = -(2 / (3 * Real.pi)) := by
  rw [PMAction.RunningCoefficients.bContent_formula]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem log_muon_bounds :
    (5.331 : ℝ) < Real.log PMFermionConstants.RowTemplate.muon ∧
      Real.log PMFermionConstants.RowTemplate.muon < 5.332 := by
  have hm := PMFermionConstants.RowTemplate.muon_value
  have hmpos : (0 : ℝ) < PMFermionConstants.RowTemplate.muon := by linarith [hm.1]
  have e1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have e2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hb1 := Real.exp_bound (x := 0.331) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 5) (by norm_num)
  have hb2 := Real.exp_bound (x := 0.332) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 5) (by norm_num)
  rw [abs_le] at hb1 hb2
  have hx1 : Real.exp 0.331 ≤ 1.3925 := by
    have h := hb1.2
    generalize Real.exp 0.331 = E at h ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hx2 : 1.39367 ≤ Real.exp 0.332 := by
    have h := hb2.1
    generalize Real.exp 0.332 = E at h ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have s1 : Real.exp 5.331 = Real.exp 1 ^ 5 * Real.exp 0.331 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have s2 : Real.exp 5.332 = Real.exp 1 ^ 5 * Real.exp 0.332 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have p1 : Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ e2 (Real.exp_pos 1).le (by norm_num)
  have p2 : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
    pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt hmpos, s1]
    have := mul_lt_mul p1 hx1 (Real.exp_pos _) (by norm_num)
    have h' : (2.7182818286 : ℝ) ^ 5 * 1.3925 < 206.7682722 := by norm_num
    linarith [hm.1]
  · rw [Real.log_lt_iff_lt_exp hmpos, s2]
    have := mul_lt_mul p2 hx2 (by norm_num) (by positivity)
    have h' : (206.7682723 : ℝ) < (2.7182818283 : ℝ) ^ 5 * 1.39367 := by norm_num
    linarith [hm.2]

/-- `1/alpha_r`, the coupling read at the muon mass. -/
def runningAlphaInv : ℝ :=
  1 / PMConstants.Values.alpha +
    ((PMAction.RunningCoefficients.bContent 0 2 0 : ℚ) : ℝ) / (2 * Real.pi) *
      Real.log PMFermionConstants.RowTemplate.muon

/-- `alpha_r/pi`. -/
def aPi : ℝ := 1 / (Real.pi * runningAlphaInv)

/-- The two-loop number `H2` (supplied). -/
def twoLoop : ℝ := 6.743

/-- `α³ L/(4π³)` with `L = ln(m_μ²/m_e²) = 2 ln m_μ`: the third-order term of van Ritbergen-Stuart's
coupling `α_e(m_μ) = α/(1 − (α/3π)L) + α³L/(4π²)` (their eq. 8), divided by `π`. -/
def aCube : ℝ :=
  PMConstants.Values.alpha ^ 3 * Real.log PMFermionConstants.RowTemplate.muon / (2 * Real.pi ^ 3)

/-- `α_e(m_μ)/π`, the coupling the radiative coefficients are quoted with. -/
def aPiE : ℝ := aPi + aCube

/-- **The electron-mass shift of the one-loop function**, leading term:
`g(r) − g(0) = −24 r (ln r + 17/6)` with `g(0) = 25/4 − π²` (the massive-daughter one-loop
inclusive integral; the remainder is `O(r² ln² r)`, below `1e-8`). -/
def massShift : ℝ := -24 * r * (Real.log r + 17 / 6)

/-- **`Δq⁽¹⁾`**, the one-loop term with the massive electron: `(α_e/π)(H1 + Δg/2)`. -/
def oneLoopTerm : ℝ := aPiE * ((25 / 8 - Real.pi ^ 2 / 2) + massShift / 2)

/-- The electron-mass term at two loops (Pak-Czarnecki), `−0.4 ppm` of the rate. -/
def electronMassTwoLoop : ℝ := -4e-7

/-- **`Δq⁽²⁾`**: `H2 (α_e/π)² + ` the two-loop electron-mass term. -/
def twoLoopTerm : ℝ := twoLoop * aPiE ^ 2 + electronMassTwoLoop

/-- **`X₃`**, the three-loop coefficient at the physical electron-muon mass ratio:
`−15.3` (Fael-Schönwald-Steinhauser, arXiv:2011.13654). -/
def threeLoop : ℝ := -15.3

/-- **The loop coefficients of the radiative correction.** Orders zero and one to three are known;
the central value sets orders four to six to zero. -/
def loopCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => (25 / 8 - Real.pi ^ 2 / 2) + massShift / 2
  | 2 => twoLoop + electronMassTwoLoop / aPiE ^ 2
  | 3 => threeLoop
  | _ => 0

/-- **`Δq` through six loops**: the truncation of the loop series at order `aPiE^6`. -/
def deltaQ : ℝ := truncate loopCoeff aPiE 6

/-- The same through six loops with free values in orders three to six and a tail. -/
def deltaQWith (X3 c4 c5 c6 rest : ℝ) : ℝ :=
  oneLoopTerm + twoLoopTerm + X3 * aPiE ^ 3 + c4 * aPiE ^ 4 +
    c5 * aPiE ^ 5 + c6 * aPiE ^ 6 + rest

/-- **The radiative factor**: the width is `Γ₀ (f(r) + Δq)`, the form of the defined integrals
(the corrections add to the phase factor), so the factor on the tree width `Γ₀ f(r)` is
`1 + Δq/f(r)`. `Δq` is the loop series through six loops. -/
def radiativeFactor : ℝ := 1 + truncate loopCoeff aPiE 6 / phaseFactor

theorem radiativeFactor_eq_deltaQ : radiativeFactor = 1 + deltaQ / phaseFactor := rfl

/-- **The W propagator factor** `1 + (3/5) m_mu^2/M_W^2`, E8 `M_W`. -/
def wFactor : ℝ :=
  WPropagator.firstOrder (PMFermionConstants.RowTemplate.muon * PMConstants.ElectroweakBounds.electronGeV)
    (PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling PMConstants.ElectroweakBounds.electronGeV)

theorem runningAlphaInv_bounds : (135.9044 : ℝ) < runningAlphaInv ∧ runningAlphaInv < 135.9048 := by
  have ha1 : (0.007297352562 : ℝ) < PMConstants.Values.alpha := PMConstants.Values.alpha_bounds.1
  have ha2 : PMConstants.Values.alpha < (0.007297352563 : ℝ) := PMConstants.Values.alpha_bounds.2
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have hL := log_muon_bounds
  have hapos : (0 : ℝ) < PMConstants.Values.alpha := by linarith
  have hi1 : (137.035999 : ℝ) < 1 / PMConstants.Values.alpha := by
    rw [lt_div_iff₀ hapos]; nlinarith
  have hi2 : 1 / PMConstants.Values.alpha < (137.036 : ℝ) := by
    rw [div_lt_iff₀ hapos]; nlinarith
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have c1 : (0.21220659 : ℝ) < 2 / (3 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have c2 : 2 / (3 * Real.pi) < (0.212206591 : ℝ) := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hr : runningAlphaInv = 1 / PMConstants.Values.alpha -
      2 / (3 * Real.pi) * Real.log PMFermionConstants.RowTemplate.muon := by
    unfold runningAlphaInv; rw [running_coefficient]; ring
  have m1 : 2 / (3 * Real.pi) * Real.log PMFermionConstants.RowTemplate.muon < 0.212206591 * 5.332 :=
    mul_lt_mul'' c2 hL.2 (by positivity) (by linarith [hL.1])
  have m2 : (0.21220659 : ℝ) * 5.331 < 2 / (3 * Real.pi) * Real.log PMFermionConstants.RowTemplate.muon :=
    mul_lt_mul'' c1 hL.1 (by norm_num) (by norm_num)
  rw [hr]
  constructor <;> linarith

theorem aPi_bounds : (0.0023421533 : ℝ) < aPi ∧ aPi < 0.0023421603 := by
  have hX := runningAlphaInv_bounds
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have hXpos : (0 : ℝ) < runningAlphaInv := by linarith [hX.1]
  have hP1 : (3.14159265358979 : ℝ) * 135.9044 < Real.pi * runningAlphaInv :=
    mul_lt_mul'' hp1 hX.1 (by norm_num) (by norm_num)
  have hP2 : Real.pi * runningAlphaInv < (3.14159265358980 : ℝ) * 135.9048 :=
    mul_lt_mul'' hp2 hX.2 (Real.pi_pos.le) hXpos.le
  have hPpos : (0 : ℝ) < Real.pi * runningAlphaInv := by linarith
  unfold aPi
  constructor
  · rw [lt_div_iff₀ hPpos]; nlinarith
  · rw [div_lt_iff₀ hPpos]; nlinarith

theorem aCube_bounds : (3.3e-8 : ℝ) < aCube ∧ aCube < 3.4e-8 := by
  have ha1 : (0.007297352562 : ℝ) < PMConstants.Values.alpha := PMConstants.Values.alpha_bounds.1
  have ha2 : PMConstants.Values.alpha < (0.007297352563 : ℝ) := PMConstants.Values.alpha_bounds.2
  have hL := log_muon_bounds
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have c1 : (0.007297352562 : ℝ) ^ 3 < PMConstants.Values.alpha ^ 3 :=
    pow_lt_pow_left₀ ha1 (by norm_num) (by norm_num)
  have c2 : PMConstants.Values.alpha ^ 3 < (0.007297352563 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ ha2 (by linarith) (by norm_num)
  have p1 : (3.14159265358979 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ hp1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 3 < (3.14159265358980 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hp2 Real.pi_pos.le (by norm_num)
  have m1 := mul_lt_mul'' c1 hL.1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' c2 hL.2 (by positivity) (by linarith [hL.1])
  have hd : (0 : ℝ) < 2 * Real.pi ^ 3 := by positivity
  unfold aCube
  constructor
  · rw [lt_div_iff₀ hd]; norm_num at p1 p2 m1 m2 ⊢; nlinarith
  · rw [div_lt_iff₀ hd]; norm_num at p1 p2 m1 m2 ⊢; nlinarith

theorem aPiE_bounds : (0.0023421863 : ℝ) < aPiE ∧ aPiE < 0.0023421943 := by
  have h1 := aPi_bounds
  have h2 := aCube_bounds
  unfold aPiE
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem deltaQ_eq :
    deltaQ = oneLoopTerm + twoLoopTerm + threeLoop * aPiE ^ 3 := by
  have ha : aPiE ≠ 0 := by linarith [aPiE_bounds.1]
  unfold deltaQ
  rw [truncate]
  norm_num [loopCoeff, Finset.sum_range_succ, oneLoopTerm, twoLoopTerm]
  field_simp [ha]

theorem log_r_eq : Real.log r = -2 * Real.log PMFermionConstants.RowTemplate.muon := by
  unfold r
  rw [one_div, Real.log_inv, Real.log_pow]
  push_cast
  ring

theorem massShift_bounds : (4.3947e-3 : ℝ) < massShift ∧ massShift < 4.3959e-3 := by
  have hr := r_bounds
  have hL := log_muon_bounds
  have k1 : (7.82866 : ℝ) < 2 * Real.log PMFermionConstants.RowTemplate.muon - 17 / 6 := by
    linarith [hL.1]
  have k2 : 2 * Real.log PMFermionConstants.RowTemplate.muon - 17 / 6 < (7.83067 : ℝ) := by
    linarith [hL.2]
  have m1 := mul_lt_mul'' hr.1 k1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' hr.2 k2 (by linarith [hr.1]) (by linarith)
  unfold massShift
  rw [log_r_eq]
  constructor <;> nlinarith

/-- The known part of `Δq`, orders one and two, with the bounds used below. -/
theorem knownLoop_bounds :
    (-0.004197173 : ℝ) < oneLoopTerm + twoLoopTerm ∧
      oneLoopTerm + twoLoopTerm < (-0.004197149 : ℝ) := by
  have ha := aPiE_bounds
  have hm := massShift_bounds
  have hp1 : (3.14159265358979 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < (3.14159265358980 : ℝ) := by linarith [Real.pi_lt_d20]
  have hH1 : (-1.8098022006 : ℝ) < 25 / 8 - Real.pi ^ 2 / 2 := by nlinarith
  have hH2 : 25 / 8 - Real.pi ^ 2 / 2 < (-1.8098022005 : ℝ) := by nlinarith
  have hX1 : (-1.8076049 : ℝ) < (25 / 8 - Real.pi ^ 2 / 2) + massShift / 2 := by linarith [hm.1]
  have hX2 : (25 / 8 - Real.pi ^ 2 / 2) + massShift / 2 < (-1.8076034 : ℝ) := by linarith [hm.2]
  have hapos : (0 : ℝ) < aPiE := by linarith [ha.1]
  have q1l : (0.0023421943 : ℝ) * (-1.8076049) < oneLoopTerm := by
    unfold oneLoopTerm
    nlinarith [mul_pos hapos (by linarith : (0 : ℝ) < (25 / 8 - Real.pi ^ 2 / 2) + massShift / 2 + 1.8076049)]
  have q1u : oneLoopTerm < (0.0023421863 : ℝ) * (-1.8076034) := by
    unfold oneLoopTerm
    nlinarith [mul_pos hapos (by linarith : (0 : ℝ) < -1.8076034 - ((25 / 8 - Real.pi ^ 2 / 2) + massShift / 2))]
  have s1 : (0.0023421863 : ℝ) ^ 2 < aPiE ^ 2 := pow_lt_pow_left₀ ha.1 (by norm_num) (by norm_num)
  have s2 : aPiE ^ 2 < (0.0023421943 : ℝ) ^ 2 := pow_lt_pow_left₀ ha.2 hapos.le (by norm_num)
  unfold twoLoopTerm twoLoop electronMassTwoLoop
  constructor <;> linarith

/-- **The radiative factor with the massive electron through three loops**:
`0.995801845-0.995801870` (`Δq⁽¹⁾ = −4233.75 ppm`, MuLan's `−4233.7`; `Δq⁽²⁾ = +36.59 ppm`;
`X₃ = −15.3` contributes about `−0.20 ppm`). -/
theorem radiativeFactor_bounds :
    (0.995801845 : ℝ) < radiativeFactor ∧ radiativeFactor < 0.995801870 := by
  obtain ⟨hQ1, hQ2⟩ := knownLoop_bounds
  have ha := aPiE_bounds
  have hf := phase_bounds
  have hapos : (0 : ℝ) < aPiE := by linarith [ha.1]
  have hT1 : (-1.965895e-7 : ℝ) < threeLoop * aPiE ^ 3 := by
    unfold threeLoop
    have s3 : aPiE ^ 3 < (0.0023421943 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ ha.2 hapos.le (by norm_num)
    have h3 : (-15.3 : ℝ) * (0.0023421943 : ℝ) ^ 3 < (-15.3 : ℝ) * aPiE ^ 3 := by
      nlinarith [s3]
    have hnum : (-1.965895e-7 : ℝ) < (-15.3 : ℝ) * (0.0023421943 : ℝ) ^ 3 := by
      norm_num
    linarith
  have hT2 : threeLoop * aPiE ^ 3 < (-1.965874e-7 : ℝ) := by
    unfold threeLoop
    have s3 : (0.0023421863 : ℝ) ^ 3 < aPiE ^ 3 :=
      pow_lt_pow_left₀ ha.1 (by norm_num) (by norm_num)
    have h3 : (-15.3 : ℝ) * aPiE ^ 3 < (-15.3 : ℝ) * (0.0023421863 : ℝ) ^ 3 := by
      nlinarith [s3]
    have hnum : (-15.3 : ℝ) * (0.0023421863 : ℝ) ^ 3 < (-1.965874e-7 : ℝ) := by
      norm_num
    linarith
  have hD1 : (-0.0041973695895 : ℝ) < deltaQ := by
    rw [deltaQ_eq]
    linarith
  have hD2 : deltaQ < (-0.0041973455874 : ℝ) := by
    rw [deltaQ_eq]
    linarith
  have hfpos : (0 : ℝ) < phaseFactor := by linarith [hf.1]
  have d1 : (-0.004198155 : ℝ) < deltaQ / phaseFactor := by
    rw [lt_div_iff₀ hfpos]
    linarith [hf.2]
  have d2 : deltaQ / phaseFactor < (-0.004198130 : ℝ) := by
    rw [div_lt_iff₀ hfpos]
    linarith [hf.1]
  rw [radiativeFactor_eq_deltaQ]
  constructor <;> linarith

/-- **The radiative factor over the unknown higher orders.** For `X₃` in `[-17.6, -13.0]`, orders
four to six bounded by `1000`, and a remainder below `1e-12`, the factor lies in
`0.99580175-0.99580195`. This is the plain-real interval lemma; the product bounds are explicit. -/
theorem radiativeFactor_interval
    (fm A B X3 c4 c5 c6 rest : ℝ)
    (hfm1 : (0.99981294 : ℝ) < fm) (hfm2 : fm < 0.99981296)
    (hA1 : (0.0023421863 : ℝ) < A) (hA2 : A < 0.0023421943)
    (hB1 : (-0.004197173 : ℝ) < B) (hB2 : B < -0.004197149)
    (hX3lo : (-17.6 : ℝ) ≤ X3) (hX3hi : X3 ≤ -13.0)
    (hc4 : |c4| ≤ 1000) (hc5 : |c5| ≤ 1000) (hc6 : |c6| ≤ 1000)
    (hrest : |rest| ≤ 1e-12) :
    (0.99580175 : ℝ) <
        1 + (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) / fm ∧
      1 + (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) / fm <
        0.99580195 := by
  have hApos : (0 : ℝ) < A := by linarith
  have hfmpos : (0 : ℝ) < fm := by linarith
  have hA4hi : A ^ 4 ≤ (0.0023421943 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hApos.le hA2.le 4
  have hA5hi : A ^ 5 ≤ (0.0023421943 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hApos.le hA2.le 5
  have hA6hi : A ^ 6 ≤ (0.0023421943 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hApos.le hA2.le 6
  have hA3hi : A ^ 3 ≤ (0.0023421943 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hApos.le hA2.le 3
  have hA3lo : (0.0023421863 : ℝ) ^ 3 ≤ A ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hA1.le 3
  have hA4nn : (0 : ℝ) ≤ A ^ 4 := pow_nonneg hApos.le 4
  have hA5nn : (0 : ℝ) ≤ A ^ 5 := pow_nonneg hApos.le 5
  have hA6nn : (0 : ℝ) ≤ A ^ 6 := pow_nonneg hApos.le 6
  have hA3nn : (0 : ℝ) ≤ A ^ 3 := pow_nonneg hApos.le 3
  have hc4lo : (-1000 : ℝ) ≤ c4 := (abs_le.mp hc4).1
  have hc4hi : c4 ≤ 1000 := (abs_le.mp hc4).2
  have hc5lo : (-1000 : ℝ) ≤ c5 := (abs_le.mp hc5).1
  have hc5hi : c5 ≤ 1000 := (abs_le.mp hc5).2
  have hc6lo : (-1000 : ℝ) ≤ c6 := (abs_le.mp hc6).1
  have hc6hi : c6 ≤ 1000 := (abs_le.mp hc6).2
  have h4lo : (-1000 : ℝ) * (0.0023421943 : ℝ) ^ 4 ≤ c4 * A ^ 4 := by
    have h1 : (-1000 : ℝ) * (0.0023421943 : ℝ) ^ 4 ≤ (-1000 : ℝ) * A ^ 4 := by
      nlinarith [hA4hi]
    have h2 : (-1000 : ℝ) * A ^ 4 ≤ c4 * A ^ 4 :=
      mul_le_mul_of_nonneg_right hc4lo hA4nn
    linarith
  have h5lo : (-1000 : ℝ) * (0.0023421943 : ℝ) ^ 5 ≤ c5 * A ^ 5 := by
    have h1 : (-1000 : ℝ) * (0.0023421943 : ℝ) ^ 5 ≤ (-1000 : ℝ) * A ^ 5 := by
      nlinarith [hA5hi]
    have h2 : (-1000 : ℝ) * A ^ 5 ≤ c5 * A ^ 5 :=
      mul_le_mul_of_nonneg_right hc5lo hA5nn
    linarith
  have h6lo : (-1000 : ℝ) * (0.0023421943 : ℝ) ^ 6 ≤ c6 * A ^ 6 := by
    have h1 : (-1000 : ℝ) * (0.0023421943 : ℝ) ^ 6 ≤ (-1000 : ℝ) * A ^ 6 := by
      nlinarith [hA6hi]
    have h2 : (-1000 : ℝ) * A ^ 6 ≤ c6 * A ^ 6 :=
      mul_le_mul_of_nonneg_right hc6lo hA6nn
    linarith
  have h4hi : c4 * A ^ 4 ≤ 1000 * (0.0023421943 : ℝ) ^ 4 := by
    have h1 : c4 * A ^ 4 ≤ 1000 * A ^ 4 :=
      mul_le_mul_of_nonneg_right hc4hi hA4nn
    have h2 : 1000 * A ^ 4 ≤ 1000 * (0.0023421943 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hA4hi (by norm_num)
    linarith
  have h5hi : c5 * A ^ 5 ≤ 1000 * (0.0023421943 : ℝ) ^ 5 := by
    have h1 : c5 * A ^ 5 ≤ 1000 * A ^ 5 :=
      mul_le_mul_of_nonneg_right hc5hi hA5nn
    have h2 : 1000 * A ^ 5 ≤ 1000 * (0.0023421943 : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hA5hi (by norm_num)
    linarith
  have h6hi : c6 * A ^ 6 ≤ 1000 * (0.0023421943 : ℝ) ^ 6 := by
    have h1 : c6 * A ^ 6 ≤ 1000 * A ^ 6 :=
      mul_le_mul_of_nonneg_right hc6hi hA6nn
    have h2 : 1000 * A ^ 6 ≤ 1000 * (0.0023421943 : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_left hA6hi (by norm_num)
    linarith
  have hX3lo' : (-17.6 : ℝ) * (0.0023421943 : ℝ) ^ 3 ≤ X3 * A ^ 3 := by
    have h1 : (-17.6 : ℝ) * A ^ 3 ≤ X3 * A ^ 3 :=
      mul_le_mul_of_nonneg_right hX3lo hA3nn
    have h2 : (-17.6 : ℝ) * (0.0023421943 : ℝ) ^ 3 ≤ (-17.6 : ℝ) * A ^ 3 := by
      nlinarith [hA3hi]
    linarith
  have hX3hiR : X3 ≤ (-13 : ℝ) := by linarith [hX3hi]
  have hX3hi' : X3 * A ^ 3 ≤ (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 := by
    have h1 : X3 * A ^ 3 ≤ (-13 : ℝ) * A ^ 3 :=
      mul_le_mul_of_nonneg_right hX3hiR hA3nn
    have h2 : (-13 : ℝ) * A ^ 3 ≤ (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 := by
      nlinarith [hA3lo]
    linarith
  have hrestlo : (-1e-12 : ℝ) ≤ rest := (abs_le.mp hrest).1
  have hresthi : rest ≤ 1e-12 := (abs_le.mp hrest).2
  have hnumlo :
      (-0.004197173 : ℝ) + (-17.6 : ℝ) * (0.0023421943 : ℝ) ^ 3 -
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) - 1e-12 ≤
        B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest := by
    linarith [hB1, hX3lo', h4lo, h5lo, h6lo, hrestlo]
  have hnumhi :
      B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest ≤
        (-0.004197149 : ℝ) + (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 +
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) + 1e-12 := by
    linarith [hB2, hX3hi', h4hi, h5hi, h6hi, hresthi]
  have hnumHighNeg :
      (-0.004197149 : ℝ) + (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 +
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) + 1e-12 < 0 := by
    norm_num
  have hnumNeg : B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest < 0 :=
    lt_of_le_of_lt hnumhi hnumHighNeg
  have hdivlo :
      ((-0.004197173 : ℝ) + (-17.6 : ℝ) * (0.0023421943 : ℝ) ^ 3 -
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) - 1e-12) / 0.99981294 ≤
        (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) / fm := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 0.99981294) hfmpos]
    have h1 : ((-0.004197173 : ℝ) + (-17.6 : ℝ) * (0.0023421943 : ℝ) ^ 3 -
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) - 1e-12) * fm ≤
        (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) * fm :=
      mul_le_mul_of_nonneg_right hnumlo hfmpos.le
    have h2 : (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) * fm ≤
        (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) * 0.99981294 :=
      mul_le_mul_of_nonpos_left hfm1.le hnumNeg.le
    linarith
  have hdivhi :
      (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) / fm ≤
        ((-0.004197149 : ℝ) + (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 +
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) + 1e-12) / 0.99981296 := by
    rw [div_le_div_iff₀ hfmpos (by norm_num : (0 : ℝ) < 0.99981296)]
    have h1 : (B + X3 * A ^ 3 + c4 * A ^ 4 + c5 * A ^ 5 + c6 * A ^ 6 + rest) * 0.99981296 ≤
        ((-0.004197149 : ℝ) + (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 +
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) + 1e-12) * 0.99981296 :=
      mul_le_mul_of_nonneg_right hnumhi (by norm_num)
    have h2 : ((-0.004197149 : ℝ) + (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 +
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) + 1e-12) * 0.99981296 ≤
        ((-0.004197149 : ℝ) + (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 +
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) + 1e-12) * fm :=
      mul_le_mul_of_nonpos_left hfm2.le hnumHighNeg.le
    linarith
  have hlow : (0.99580175 : ℝ) <
      1 + ((-0.004197173 : ℝ) + (-17.6 : ℝ) * (0.0023421943 : ℝ) ^ 3 -
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) - 1e-12) / 0.99981294 := by
    norm_num
  have hhigh : 1 + ((-0.004197149 : ℝ) + (-13 : ℝ) * (0.0023421863 : ℝ) ^ 3 +
          1000 * ((0.0023421943 : ℝ) ^ 4 + (0.0023421943 : ℝ) ^ 5 +
            (0.0023421943 : ℝ) ^ 6) + 1e-12) / 0.99981296 < 0.99580195 := by
    norm_num
  constructor <;> linarith

/-- **The radiative factor with the higher orders as unknowns.** Instantiation of
`radiativeFactor_interval` on the substrate's `phaseFactor`, `aPiE` and known one- and two-loop
terms. -/
theorem radiativeFactor_true_bounds (X3 c4 c5 c6 rest : ℝ)
    (hX3lo : (-17.6 : ℝ) ≤ X3) (hX3hi : X3 ≤ -13.0)
    (hc4 : |c4| ≤ 1000) (hc5 : |c5| ≤ 1000) (hc6 : |c6| ≤ 1000)
    (hrest : |rest| ≤ 1e-12) :
    (0.99580175 : ℝ) < 1 + deltaQWith X3 c4 c5 c6 rest / phaseFactor ∧
      1 + deltaQWith X3 c4 c5 c6 rest / phaseFactor < 0.99580195 := by
  have hA := aPiE_bounds
  have hB := knownLoop_bounds
  have hf := phase_bounds
  simpa only [deltaQWith] using
    radiativeFactor_interval phaseFactor aPiE (oneLoopTerm + twoLoopTerm) X3 c4 c5 c6 rest
      hf.1 hf.2 hA.1 hA.2 hB.1 hB.2 hX3lo hX3hi hc4 hc5 hc6 hrest

theorem wFactor_bounds : (1.000001074 : ℝ) < wFactor ∧ wFactor < 1.000001075 := by
  have hm := PMFermionConstants.RowTemplate.muon_value
  have hW := PMConstants.ElectroweakBounds.w_squared_bounds
  have he : PMConstants.ElectroweakBounds.electronGeV = 0.00051099895069 := by
    rw [PMConstants.ElectroweakBounds.electronGeV, PMSubstrate.SIUnits.electronMassGeV_eq,
      ← PMSubstrate.SIUnits.electronMassMeVRat_cast]
    norm_num [PMSubstrate.SIUnits.electronMassMeVRat]
  have hWpos : (0 : ℝ) <
      PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling PMConstants.ElectroweakBounds.electronGeV := by
    linarith [hW.1, (by norm_num : (0 : ℝ) < 78.96 ^ 2)]
  have hmpos : (0 : ℝ) < PMFermionConstants.RowTemplate.muon := by linarith [hm.1]
  have q1 : ((206.7682722 : ℝ) * 0.00051099895069) ^ 2 <
      (PMFermionConstants.RowTemplate.muon * 0.00051099895069) ^ 2 :=
    pow_lt_pow_left₀ (by nlinarith) (by norm_num) (by norm_num)
  have q2 : (PMFermionConstants.RowTemplate.muon * 0.00051099895069) ^ 2 <
      ((206.7682723 : ℝ) * 0.00051099895069) ^ 2 :=
    pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
  unfold wFactor WPropagator.firstOrder
  rw [he] at hW hWpos ⊢
  set W := PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling 0.00051099895069
  set M := (PMFermionConstants.RowTemplate.muon * 0.00051099895069) ^ 2
  constructor
  · have : (1.074e-6 : ℝ) * W < 3 / 5 * M := by nlinarith [hW.2]
    have h2 : (1.074e-6 : ℝ) < 3 / 5 * M / W := by rw [lt_div_iff₀ hWpos]; linarith
    linarith
  · have : 3 / 5 * M < (1.075e-6 : ℝ) * W := by nlinarith [hW.1]
    have h2 : 3 / 5 * M / W < (1.075e-6 : ℝ) := by rw [div_lt_iff₀ hWpos]; linarith
    linarith

/-- `ε = m_μ²/M_W²` (E8 `M_W`). -/
def muonEps : ℝ :=
  (PMFermionConstants.RowTemplate.muon * PMConstants.ElectroweakBounds.electronGeV) ^ 2 /
    PMConstants.GaugeSpectrum.wMassSquared PMSubstrate.causalCoupling
      PMConstants.ElectroweakBounds.electronGeV

theorem wFactor_eq : wFactor = 1 + 3 / 5 * muonEps := by
  unfold wFactor WPropagator.firstOrder muonEps
  ring

theorem muonEps_bounds : (1.79e-6 : ℝ) < muonEps ∧ muonEps < 1.7917e-6 := by
  have h := wFactor_bounds
  rw [wFactor_eq] at h
  constructor <;> linarith [h.1, h.2]

/-- **The W factor's application** (W4). Let `ρ` be the normalized massive-electron contact spectrum
in `y = q²/m²`, with first moment `m₁` (a value of a defined continuum integral: `0.30004`,
`tools/w_factor_check.py`; here `0.299 ≤ m₁ ≤ 0.301`), and `L` the longitudinal `q^μq^ν/M_W²` term
relative to the rate (`|L| ≤ 1e-9`; the tool gives `−8.4e-11` at the E8 values). Then the true W factor
`∫ ρ/(1 − εy)² + L` (`WPropagator.transverse_bounds`) lies in `(1.00000105, 1.0000011)`, which
contains the first-order `wFactor`. -/
theorem w_application (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Set.Icc 0 1))
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ y) (hn : ∫ y in (0 : ℝ)..1, ρ y = 1)
    (hm1 : (0.299 : ℝ) ≤ ∫ y in (0 : ℝ)..1, y * ρ y ∧ ∫ y in (0 : ℝ)..1, y * ρ y ≤ 0.301)
    (L : ℝ) (hL : |L| ≤ 1e-9) :
    (1.00000105 : ℝ) < (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - muonEps * y)) ^ 2) + L ∧
      (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - muonEps * y)) ^ 2) + L < 1.0000011 := by
  obtain ⟨e1, e2⟩ := muonEps_bounds
  obtain ⟨t1, t2⟩ := WPropagator.transverse_bounds ρ hc h0 hn (ε := muonEps) (by linarith)
    (by linarith)
  obtain ⟨l1, l2⟩ := abs_le.mp hL
  set m1 := ∫ y in (0 : ℝ)..1, y * ρ y
  have p1 : (1.79e-6 : ℝ) * 0.299 ≤ muonEps * m1 := mul_le_mul e1.le hm1.1 (by norm_num) (by linarith)
  have p2 : muonEps * m1 ≤ (1.7917e-6 : ℝ) * 0.301 :=
    mul_le_mul e2.le hm1.2 (by linarith [hm1.1]) (by norm_num)
  have p3 : muonEps ^ 2 ≤ (1.7917e-6 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) e2.le 2
  constructor <;> nlinarith

/-- **The lifetime with unknown higher orders and the true W factor.** For `X₃` in
`[-17.6, -13.0]`, orders four to six bounded by `1000`, a tail below `1e-12`, and any W factor in
`(1.00000105, 1.0000011)`, the lifetime is `2.1969723-2.1969825 us`. -/
theorem muonLifetime_true
    (X3 c4 c5 c6 rest Φ : ℝ)
    (hX3lo : (-17.6 : ℝ) ≤ X3) (hX3hi : X3 ≤ -13.0)
    (hc4 : |c4| ≤ 1000) (hc5 : |c5| ≤ 1000) (hc6 : |c6| ≤ 1000)
    (hrest : |rest| ≤ 1e-12)
    (hΦ : (1.00000105 : ℝ) < Φ ∧ Φ < 1.0000011) :
    (2.1969723e-6 : ℝ) <
        treeLifetimeSeconds / ((1 + deltaQWith X3 c4 c5 c6 rest / phaseFactor) * Φ) ∧
      treeLifetimeSeconds / ((1 + deltaQWith X3 c4 c5 c6 rest / phaseFactor) * Φ) <
        2.1969825e-6 := by
  obtain ⟨hf1, hf2⟩ := radiativeFactor_true_bounds X3 c4 c5 c6 rest hX3lo hX3hi hc4 hc5 hc6 hrest
  obtain ⟨ht1, ht2⟩ := treeLifetimeSeconds_bounds
  have hqw1 : (0.99580175 : ℝ) * 1.00000105 <
      (1 + deltaQWith X3 c4 c5 c6 rest / phaseFactor) * Φ :=
    mul_lt_mul'' hf1 hΦ.1 (by norm_num) (by norm_num)
  have hqw2 : (1 + deltaQWith X3 c4 c5 c6 rest / phaseFactor) * Φ <
      (0.99580195 : ℝ) * 1.0000011 :=
    mul_lt_mul'' hf2 hΦ.2 (by linarith) (by linarith)
  have hpos : (0 : ℝ) < (1 + deltaQWith X3 c4 c5 c6 rest / phaseFactor) * Φ := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- **The muon lifetime**: tree width times the radiative factor and the W propagator factor. -/
def muonLifetimeSeconds : ℝ := treeLifetimeSeconds / (radiativeFactor * wFactor)

/-- `2.1969723-2.1969825 us`, against MuLan `2.1969803(22) us` and the PDG average
`2.1969811(22) us`. -/
theorem muonLifetimeSeconds_bounds :
    (2.1969723e-6 : ℝ) < muonLifetimeSeconds ∧ muonLifetimeSeconds < 2.1969825e-6 := by
  obtain ⟨hq1, hq2⟩ := radiativeFactor_bounds
  obtain ⟨hw1, hw2⟩ := wFactor_bounds
  obtain ⟨ht1, ht2⟩ := treeLifetimeSeconds_bounds
  have hqw1 : (0.995801845 : ℝ) * 1.000001074 < radiativeFactor * wFactor :=
    mul_lt_mul'' hq1 hw1 (by norm_num) (by norm_num)
  have hqw2 : radiativeFactor * wFactor < (0.995801870 : ℝ) * 1.000001075 :=
    mul_lt_mul'' hq2 hw2 (by linarith) (by linarith)
  have hpos : (0 : ℝ) < radiativeFactor * wFactor := by linarith
  unfold muonLifetimeSeconds
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-! ## The open channel's cost per tick

`DecayLaw` takes a per-tick cost `c` and a tick `τ`. The tick is derived
(`PMSubstrate.ClockScale.recordTick`, `1/Δ` electron time units). The muon's open channel then
costs `c = Γ τ` per tick, with `Γ` the full width in electron units (`fullWidth`). Numerically
`Γ ≈ 5.86e-16`, so `c ≈ 1.36e-17` per tick. This is the whole's Toll leak in PMAction's composite
picture: its Margin fails once the channel hands off (`MuonTransition`), and `c` is the hazard. -/

/-- The full width in electron units: tree width, radiative factor, W propagator. -/
def fullWidth : ℝ := width * radiativeFactor * wFactor

/-- **The muon channel in the six-pillar form** (`PersistenceMechanics.Decay.DecayChannel`, one slot
convention for every library). Toll: `c0 = 1`. Capacity: the final states, phase space with the
massive electron, `m^5 f(r)/(192 pi^3)` (the spin sum is folded into this integral, `MuonRate`).
Map: `1`, a same-generation lepton current (lepton universality; tested by `TauLeptonic`).
Protocol: the coupling joining the two currents, `G_F^2` with the W propagator. Governor: `1`, the
charged current is open. Margin: the radiative dressing. -/
def muonChannel : PersistenceMechanics.Decay.DecayChannel :=
  { capacity := PMFermionConstants.RowTemplate.muon ^ 5 / (192 * Real.pi ^ 3) * phaseFactor
    map := 1
    protocol := (PMConstants.Values.fermi 1) ^ 2 * wFactor
    governor := 1
    toll := 1
    margin := radiativeFactor
    action := 0 }

/-- The channel's rate is the full width. -/
theorem muonChannel_rate : PersistenceMechanics.Decay.rate 1 muonChannel = fullWidth := by
  unfold PersistenceMechanics.Decay.rate muonChannel fullWidth width
  dsimp only
  simp only [neg_zero, Real.exp_zero]
  ring

/-- The open channel's cost per physical tick. -/
def tickCost : ℝ := fullWidth * PMSubstrate.ClockScale.recordTick.electronUnits

/-- Cost per tick divided by the tick is the width. -/
theorem tick_hazard : tickCost / PMSubstrate.ClockScale.recordTick.electronUnits = fullWidth :=
  mul_div_cancel_right₀ _ (ne_of_gt PMSubstrate.ClockScale.recordTick.positive)

/-- **The lifetime is the tick law's.** Survival over `n` ticks is `exp(-c n)` (`DecayLaw.ticks_exact`
at `β = 1`), and the mean life in seconds is the electron time over `c / τ`. -/
theorem lifetime_from_ticks :
    muonLifetimeSeconds =
      PhysicalUnits.electronTime / (tickCost / PMSubstrate.ClockScale.recordTick.electronUnits) ∧
    ∀ n : ℕ, ∏ _i : Fin n, Real.exp (-1 * tickCost) = Real.exp (-1 * (tickCost * n)) := by
  refine ⟨?_, fun n => DecayLaw.ticks_exact 1 tickCost n⟩
  rw [tick_hazard, muonLifetimeSeconds, treeLifetimeSeconds, fullWidth, div_div]
  ring

end PMElementaryParticlesDecay.MuonDecay
