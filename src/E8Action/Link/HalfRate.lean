import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# A wave at rest has half of its rate, and how wide it is

A wave of a line has an amplitude `x` and what belongs to it, `p`, with the bill `(p² + ω² x²)/2`. All that is asked for is that the two do not go together: `x p − p x = i`.

* `half`: **then no state costs less than `ω/2`.**
* `reaches`: a state costs just that exactly if `p ψ = i ω x ψ`.
* `spread`: **and then the mean square of `x` is `1/(2ω)`.** So the width in `LineSwing` is no premise.
* `shift`: the two are there for each amplitude: `p` is what moves it, `−i d/dx`, and the product rule gives `x p − p x = i`. `state`: the bell `exp(−ω x²/2)` is the state that costs `ω/2`.

So the premise of `LineSwing`, that each wave of a line has half of its rate in its least state, is a theorem for small swings.
-/

noncomputable section
namespace E8Action.HalfRate
open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The bill of `ψ`, with `xψ` and `pψ` what the two make of it. -/
def bill (ω : ℝ) (xψ pψ : E) : ℝ := (‖pψ‖ ^ 2 + ω ^ 2 * ‖xψ‖ ^ 2) / 2

/-- The bill is the least one and a square. `apart` is the mean of `x p − p x = i`. -/
theorem square (ω : ℝ) {ψ xψ pψ : E} (apart : inner ℂ xψ pψ - inner ℂ pψ xψ = I * (‖ψ‖ ^ 2 : ℝ)) :
    bill ω xψ pψ = ω / 2 * ‖ψ‖ ^ 2 + ‖(ω : ℂ) • xψ + I • pψ‖ ^ 2 / 2 := by
  have im : (inner ℂ xψ pψ).im = ‖ψ‖ ^ 2 / 2 := by
    have c : inner ℂ pψ xψ = (starRingEnd ℂ) (inner ℂ xψ pψ) := (inner_conj_symm _ _).symm
    rw [c] at apart
    have := congrArg Complex.im apart
    simp only [sub_im, conj_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] at this
    linarith
  have n := @norm_add_sq ℂ E _ _ _ ((ω : ℂ) • xψ) (I • pψ)
  rw [inner_smul_left, inner_smul_right, norm_smul, norm_smul, conj_ofReal] at n
  have re : RCLike.re ((ω : ℂ) * (I * inner ℂ xψ pψ)) = -(ω * (‖ψ‖ ^ 2 / 2)) := by
    rw [← im]; simp
  rw [re, norm_I, one_mul, mul_pow, show ‖(ω : ℂ)‖ ^ 2 = ω ^ 2 by rw [norm_real, Real.norm_eq_abs, sq_abs]] at n
  rw [n]; unfold bill; ring

/-- **No state costs less than half of the rate.** -/
theorem half (ω : ℝ) {ψ xψ pψ : E} (apart : inner ℂ xψ pψ - inner ℂ pψ xψ = I * (‖ψ‖ ^ 2 : ℝ)) : ω / 2 * ‖ψ‖ ^ 2 ≤ bill ω xψ pψ := by
  rw [square ω apart]; linarith [sq_nonneg ‖(ω : ℂ) • xψ + I • pψ‖]

theorem reaches (ω : ℝ) {ψ xψ pψ : E} (apart : inner ℂ xψ pψ - inner ℂ pψ xψ = I * (‖ψ‖ ^ 2 : ℝ)) : bill ω xψ pψ = ω / 2 * ‖ψ‖ ^ 2 ↔ (ω : ℂ) • xψ + I • pψ = 0 := by
  rw [square ω apart]
  constructor
  · intro h
    have : ‖(ω : ℂ) • xψ + I • pψ‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h; rw [h]; simp

/-- **The mean square of the amplitude at rest.** -/
theorem spread {ω : ℝ} (hω : 0 < ω) {ψ xψ pψ : E} (apart : inner ℂ xψ pψ - inner ℂ pψ xψ = I * (‖ψ‖ ^ 2 : ℝ)) (rest : bill ω xψ pψ = ω / 2 * ‖ψ‖ ^ 2) : ‖xψ‖ ^ 2 = 1 / (2 * ω) * ‖ψ‖ ^ 2 := by
  have z := (reaches ω apart).1 rest
  have e : ‖pψ‖ = ω * ‖xψ‖ := by
    have : I • pψ = -((ω : ℂ) • xψ) := eq_neg_of_add_eq_zero_right z
    have := congrArg norm this
    rwa [norm_smul, norm_I, one_mul, norm_neg, norm_smul, norm_real, Real.norm_eq_abs, abs_of_pos hω] at this
  unfold bill at rest
  rw [e] at rest
  field_simp
  nlinarith

/-! ## The two for an amplitude -/

/-- **What moves an amplitude does not go together with it.** -/
theorem shift {f : ℝ → ℂ} {x : ℝ} {f' : ℂ} (h : HasDerivAt f f' x) : (x : ℂ) * (-I * f') - -I * deriv (fun y : ℝ => (y : ℂ) * f y) x = I * f x := by
  have a : HasDerivAt (fun y : ℝ => (y : ℂ) * f y) (1 * f x + x * f') x := (Complex.ofRealCLM.hasDerivAt (x := x)).mul h
  rw [a.deriv]; ring

/-- **The bell costs half of the rate**, at each amplitude. -/
theorem state (ω x : ℝ) : -(deriv (deriv fun y : ℝ => Real.exp (-(ω * y ^ 2 / 2))) x) / 2 + ω ^ 2 * x ^ 2 / 2 * Real.exp (-(ω * x ^ 2 / 2)) = ω / 2 * Real.exp (-(ω * x ^ 2 / 2)) := by
  have d (y : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-(ω * y ^ 2 / 2))) (Real.exp (-(ω * y ^ 2 / 2)) * -(ω * y)) y := by
    have a : HasDerivAt (fun y : ℝ => -(ω * y ^ 2 / 2)) (-(ω * y)) y := by
      refine ((((hasDerivAt_pow 2 y).const_mul ω).div_const 2).neg).congr_deriv ?_
      push_cast; ring
    exact a.exp
  have e : (deriv fun y : ℝ => Real.exp (-(ω * y ^ 2 / 2))) = fun y => Real.exp (-(ω * y ^ 2 / 2)) * -(ω * y) := funext fun y => (d y).deriv
  have l : HasDerivAt (fun y : ℝ => -(ω * y)) (-ω) x := (((hasDerivAt_id x).const_mul ω).neg).congr_deriv (by ring)
  have k : HasDerivAt (fun y : ℝ => Real.exp (-(ω * y ^ 2 / 2)) * -(ω * y)) _ x := (d x).mul l
  rw [e, k.deriv]; ring

end E8Action.HalfRate
