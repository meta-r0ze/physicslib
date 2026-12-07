import PMElementaryParticlesDecay.MuonRate
import PMElementaryParticlesDecay.RadiativeIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The muon's rate over the neutrino-pair mass

The photon touches only the mu-e line: the neutrino pair is neutral. So the radiative factor is
computed at fixed pair mass `q`, then integrated over `q` (`PairTransport.timelike_pair`: the pair
average depends only on `q`). This module gives the tree level of that split.

With `y = q^2/m^2` and a massless electron, `q^2 = m^2 - 2 m E`, so `E = m (1 - y)/2` and
`dE = (m/2) dy`.

* `rate_in_pair_mass`: `MuonRate.rate` in the variable `y` is `G^2 m^5/(192 pi^3) * F0 y`, with
  `F0 y = 2 (1 - y)^2 (1 + 2 y)`: the tree weight of the vector of mass^2 `y`, uniform in `y`
  (the Fermi contact has a constant propagator).
* `F0_integral`: `int_0^1 F0 = 1`, the `192 pi^3` normalization in the new variable.

At one loop the weight becomes `F0 - (alpha/2 pi) F1` with the abelian heavy-to-light function
`F1`, defined below by a closed form. The numerical rebuild in
`tools/radiative_f1_from_integrands.py` is not a Lean derivation of that form.
`RadiativeIntegrals.muonSelfEnergyKernel_intervalIntegrable` formalizes one regulated
piece; the inclusive regulator limit and identification with `F1` remain model premises.

* `F1_integral`: `int_0^1 F1 = pi^2 - 25/4`. Proof: one antiderivative `Phi` on `[0, 1]`. The
  dilogarithm terms enter as `Q0(y) Li2(y) + Q1(y) Li2(1 - y)` with `Q0' = 2 F0`, `Q0(0) = 0` and
  `Q1' = -2 F0`, `Q1(1) = 0`, so their `log/y` and `log/(1 - y)` leftovers are polynomials times
  logs. The logs enter as `y log y` and `(1 - y) log(1 - y)`, continuous at both ends. The dilog
  boundary terms cancel (`Q0(1) = Q1(0) = 2`); `pi^2` comes from `int F0 = 1`, `-25/4` from the
  polynomials.
-/

noncomputable section
namespace PMElementaryParticlesDecay.RadiativeFactor


/-- Tree weight of `mu -> e + (vector of mass^2 y m^2)`, V-A, massless electron. -/
def F0 (y : ℝ) : ℝ := 2 * (1 - y) ^ 2 * (1 + 2 * y)

/-- **The muon's electron spectrum in the pair-mass variable.** -/
theorem rate_in_pair_mass (G m y : ℝ) :
    MuonRate.rate G m (m * (1 - y) / 2) * (m / 2) =
      G ^ 2 * m ^ 5 / (192 * Real.pi ^ 3) * F0 y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold MuonRate.rate F0
  field_simp
  ring

/-- **The tree weight integrates to one.** -/
theorem F0_integral : ∫ y in (0 : ℝ)..1, F0 y = 1 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => 2 * y - 2 * y ^ 3 + y ^ 4) (F0 x) x := by
    intro x _
    have h := (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
      (hasDerivAt_pow 4 x)
    convert h using 1
    unfold F0
    ring
  have hc : Continuous F0 := by unfold F0; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  norm_num

/-! ## The one-loop function and its integral -/

open Set MeasureTheory
open PMElementaryParticlesDecay.RadiativeIntegrals (dilog dilog_one dilog_eq_integral
  intervalIntegrable_neg_log_one_sub_div)

theorem dilog_zero : dilog 0 = 0 := by simp [dilog]

/-- The dilogarithm is continuous on `[0, 1]` (it is a primitive there). -/
theorem dilog_continuousOn : ContinuousOn dilog (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval' intervalIntegrable_neg_log_one_sub_div
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
  rw [uIcc_of_le zero_le_one] at h
  exact h.congr fun z hz => dilog_eq_integral hz.1 hz.2

lemma kernel_continuousAt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ContinuousAt (fun t : ℝ => -Real.log (1 - t) / t) x := by
  have h : (1 : ℝ) - x ≠ 0 := by linarith
  exact ((Real.continuousAt_log h).comp (continuousAt_const.sub continuousAt_id)).neg.div
    continuousAt_id h0.ne'

/-- `Li2' = -log(1 - z)/z` on `(0, 1)`. -/
theorem dilog_hasDerivAt {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasDerivAt dilog (-Real.log (1 - z) / z) z := by
  have hint : IntervalIntegrable (fun x : ℝ => -Real.log (1 - x) / x) volume 0 z :=
    intervalIntegrable_neg_log_one_sub_div.mono_set (by
      rw [uIcc_of_le h0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl h1.le)
  have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
    (fun x (hx : x ∈ Ioo (0 : ℝ) 1) => kernel_continuousAt hx.1 hx.2) z ⟨h0, h1⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hint hm (kernel_continuousAt h0 h1)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with x hx
  exact dilog_eq_integral hx.1.le hx.2.le

/-- A quartic, for the antiderivative's polynomials. -/
def quart (a b c d e y : ℝ) : ℝ := a * y ^ 4 + b * y ^ 3 + c * y ^ 2 + d * y + e

lemma quart_hasDerivAt (a b c d e y : ℝ) :
    HasDerivAt (quart a b c d e) (4 * a * y ^ 3 + 3 * b * y ^ 2 + 2 * c * y + d) y := by
  have h := (((((hasDerivAt_pow 4 y).const_mul a).add ((hasDerivAt_pow 3 y).const_mul b)).add
    ((hasDerivAt_pow 2 y).const_mul c)).add ((hasDerivAt_id' y).const_mul d)).add_const e
  unfold quart
  convert h using 1
  ring

lemma quart_continuous (a b c d e : ℝ) : Continuous (quart a b c d e) := by
  unfold quart; fun_prop

/-- Closed-form candidate for the one-loop weight (massless daughter, pair mass `y`).
Its integral is proved below; its equality to the regulated inclusive diagram sum is
the separate, open model premise in `DecayPremises.premisesOf .radiative`. -/
def F1 (y : ℝ) : ℝ :=
  F0 y * (Real.pi ^ 2 + 2 * dilog y - 2 * dilog (1 - y)) + 4 * y * (1 - y - 2 * y ^ 2) * Real.log y +
    2 * (1 - y) ^ 2 * (5 + 4 * y) * Real.log (1 - y) - (1 - y) * (5 + 9 * y - 6 * y ^ 2)

/-- The antiderivative of `F1` on `[0, 1]`. -/
def Phi (y : ℝ) : ℝ :=
  Real.pi ^ 2 * quart 1 (-2) 0 2 0 y + quart 2 (-4) 0 4 0 y * dilog y +
    quart (-2) 4 0 (-4) 2 y * dilog (1 - y) +
    quart 0 (-5/2) (-2/3) 3 (-2) y * (y * Real.log y) -
    quart 0 (5/2) (-5/6) (-41/6) (43/6) y * ((1 - y) * Real.log (1 - y)) -
    quart (-5/8) (-2/9) (3/2) (-2) 0 y + quart (-5/8) (5/18) (41/12) (-43/6) 0 y -
    quart (3/2) (-5) 2 5 0 y

theorem Phi_continuousOn : ContinuousOn Phi (Icc 0 1) := by
  have hD1 : ContinuousOn (fun y : ℝ => dilog (1 - y)) (Icc 0 1) :=
    dilog_continuousOn.comp (continuousOn_const.sub continuousOn_id)
      (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hL1 : Continuous fun y : ℝ => (1 - y) * Real.log (1 - y) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  unfold Phi
  exact ((((((((continuous_const.mul (quart_continuous _ _ _ _ _)).continuousOn).add
    ((quart_continuous _ _ _ _ _).continuousOn.mul dilog_continuousOn)).add
    ((quart_continuous _ _ _ _ _).continuousOn.mul hD1)).add
    (((quart_continuous _ _ _ _ _).mul Real.continuous_mul_log).continuousOn)).sub
    (((quart_continuous _ _ _ _ _).mul hL1).continuousOn)).sub
    (quart_continuous _ _ _ _ _).continuousOn).add (quart_continuous _ _ _ _ _).continuousOn).sub
    (quart_continuous _ _ _ _ _).continuousOn

theorem Phi_hasDerivAt {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : HasDerivAt Phi (F1 y) y := by
  have hy : y ≠ 0 := h0.ne'
  have hy1 : 1 - y ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) y := by
    simpa using (hasDerivAt_id' y).const_sub 1
  have hD1 := (dilog_hasDerivAt (z := 1 - y) (by linarith) (by linarith)).comp y hsub
  have hL1 := (Real.hasDerivAt_mul_log (x := 1 - y) hy1).comp y hsub
  have h := (((((((((quart_hasDerivAt 1 (-2) 0 2 0 y).const_mul (Real.pi ^ 2)).add
    ((quart_hasDerivAt 2 (-4) 0 4 0 y).mul (dilog_hasDerivAt h0 h1))).add
    ((quart_hasDerivAt (-2) 4 0 (-4) 2 y).mul hD1)).add
    ((quart_hasDerivAt 0 (-5/2) (-2/3) 3 (-2) y).mul (Real.hasDerivAt_mul_log hy))).sub
    ((quart_hasDerivAt 0 (5/2) (-5/6) (-41/6) (43/6) y).mul hL1)).sub
    (quart_hasDerivAt (-5/8) (-2/9) (3/2) (-2) 0 y)).add
    (quart_hasDerivAt (-5/8) (5/18) (41/12) (-43/6) 0 y)).sub
    (quart_hasDerivAt (3/2) (-5) 2 5 0 y))
  unfold Phi
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, sub_sub_cancel]
    unfold F1 F0 quart
    field_simp
    ring

theorem F1_intervalIntegrable : IntervalIntegrable F1 volume 0 1 := by
  have hD1 : ContinuousOn (fun y : ℝ => dilog (1 - y)) (Icc 0 1) :=
    dilog_continuousOn.comp (continuousOn_const.sub continuousOn_id)
      (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hF0 : Continuous F0 := by unfold F0; fun_prop
  have hp : ContinuousOn (fun y : ℝ => F0 y * (Real.pi ^ 2 + 2 * dilog y - 2 * dilog (1 - y)))
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hF0.continuousOn.mul ((continuousOn_const.add (continuousOn_const.mul dilog_continuousOn)).sub
      (continuousOn_const.mul hD1))
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog1 : IntervalIntegrable (fun y : ℝ => Real.log (1 - y)) volume 0 1 := by
    have := hlog.comp_sub_left 1
    norm_num at this
    exact this.symm
  have hA := hlog.continuousOn_mul (g := fun y : ℝ => 4 * y * (1 - y - 2 * y ^ 2))
    (by fun_prop)
  have hB := hlog1.continuousOn_mul (g := fun y : ℝ => 2 * (1 - y) ^ 2 * (5 + 4 * y))
    (by fun_prop)
  have hC : IntervalIntegrable (fun y : ℝ => (1 - y) * (5 + 9 * y - 6 * y ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ => (1 - y) * (5 + 9 * y - 6 * y ^ 2)).intervalIntegrable 0 1
  exact ((hp.intervalIntegrable.add hA).add hB).sub hC

/-- **The muon's one-loop number.** `int_0^1 F1 = pi^2 - 25/4`. -/
theorem F1_integral : ∫ y in (0 : ℝ)..1, F1 y = Real.pi ^ 2 - 25 / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one Phi_continuousOn
    (fun y hy => Phi_hasDerivAt hy.1 hy.2) F1_intervalIntegrable]
  unfold Phi quart
  simp only [sub_self, sub_zero, Real.log_one, Real.log_zero, mul_zero, zero_mul, dilog_one,
    dilog_zero]
  ring

/-- Common one-loop factor, with `a = alpha_r/pi`; the F1 identification is named. -/
def oneLoop (a : ℝ) : ℝ := 1 + (25/8 - Real.pi^2/2) * a

end PMElementaryParticlesDecay.RadiativeFactor
