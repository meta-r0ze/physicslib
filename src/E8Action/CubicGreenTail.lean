import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

noncomputable section
open Real Complex MeasureTheory Filter Topology
open scoped Real Topology

/-!
# Infinite cubic-lattice Green function tail

The one-dimensional discrete heat kernel `heat1 t z` is the Fourier heat kernel of
`2 - shift - shift⁻¹` on `ℤ`. Its product over the three coordinate axes is the heat kernel
of the unnormalized cubic Laplacian `6 - adjacency` on `ℤ³`, and its time integral is the
infinite-volume Green function `cubicGreen`:

`cubicGreen x = ∫ t > 0, ∏ i, heat1 t (x i) dt`.

`axisGreen n = cubicGreen (n, 0, 0)` is the bulk object used along one axis. The main
theorem `axis_green_tail` proves the continuum tail

`n * axisGreen n → 1 / (4π)`.

This is the infinite-lattice asymptotic. `TorusGreenTail` bounds the correction on a finite torus
and transfers the tail to it.
-/

namespace E8Action.CoulombKernel

/-- One-dimensional lattice heat kernel on ℤ for the Laplacian `2 - shift - shift⁻¹`. -/
def heat1 (t : ℝ) (z : ℤ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
    Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ)

def Fz (t : ℝ) (z : ℤ) (w : ℂ) : ℂ :=
  Complex.exp (-(t : ℂ) * (2 - Complex.exp (w * Complex.I) - Complex.exp (-w * Complex.I)))
    * Complex.exp (-(z : ℂ) * w * Complex.I)

lemma Fz_ofReal_re (t : ℝ) (z : ℤ) (x : ℝ) :
    (Fz t z (x : ℂ)).re = Real.exp (-t * (2 - 2 * Real.cos x)) * Real.cos ((z : ℝ) * x) := by
  unfold Fz
  have h1 : Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg]
    ring
  have h2 : -(t : ℂ) * (2 - Complex.exp ((x : ℂ) * Complex.I) -
      Complex.exp (-(x : ℂ) * Complex.I)) = (((-t * (2 - 2 * Real.cos x)) : ℝ) : ℂ) := by
    rw [show 2 - Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) =
      2 - (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)) by ring]
    rw [h1]
    push_cast
    ring
  have h3 : Complex.exp (-(z : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp (((-(z : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [h2, h3]
  rw [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (-(z : ℝ) * x) = Real.cos ((z : ℝ) * x) := by
    rw [show -(z : ℝ) * x = -((z : ℝ) * x) by ring, Real.cos_neg]
  rw [hcos]
  ring

lemma heat1_eq_re_integral (t : ℝ) (z : ℤ) :
    heat1 t z = (1 / (2 * Real.pi)) *
      (∫ x in (-Real.pi)..Real.pi, Fz t z (x : ℂ)).re := by
  unfold heat1
  have hint : IntervalIntegrable (fun x : ℝ => Fz t z (x : ℂ)) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    unfold Fz
    fun_prop
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  have hre' : (∫ x in (-Real.pi)..Real.pi, (Fz t z (x : ℂ)).re) =
      (∫ x in (-Real.pi)..Real.pi, Fz t z (x : ℂ)).re := by
    simpa [Complex.reCLM_apply] using hre
  rw [← hre']
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  exact (Fz_ofReal_re t z x).symm

lemma Fz_periodic (t : ℝ) (z : ℤ) (w : ℂ) :
    Fz t z (w + 2 * (Real.pi : ℂ)) = Fz t z w := by
  unfold Fz
  have hpi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have hnegi : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, hpi, inv_one]
  have hn : Complex.exp (-(z : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
    have hz : -(z : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
        ((-z : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hz]
    exact Complex.exp_int_mul_two_pi_mul_I (-z)
  have h1 : Complex.exp ((w + 2 * (Real.pi : ℂ)) * Complex.I) =
      Complex.exp (w * Complex.I) := by
    rw [show (w + 2 * (Real.pi : ℂ)) * Complex.I = w * Complex.I +
      2 * (Real.pi : ℂ) * Complex.I by ring, Complex.exp_add, hpi, mul_one]
  have h2 : Complex.exp (-(w + 2 * (Real.pi : ℂ)) * Complex.I) =
      Complex.exp (-w * Complex.I) := by
    rw [show -(w + 2 * (Real.pi : ℂ)) * Complex.I = -w * Complex.I +
      (-(2 * (Real.pi : ℂ) * Complex.I)) by ring, Complex.exp_add, hnegi, mul_one]
  have h3 : Complex.exp (-(z : ℂ) * (w + 2 * (Real.pi : ℂ)) * Complex.I) =
      Complex.exp (-(z : ℂ) * w * Complex.I) := by
    rw [show -(z : ℂ) * (w + 2 * (Real.pi : ℂ)) * Complex.I =
      -(z : ℂ) * w * Complex.I + (-(z : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) by ring,
      Complex.exp_add, hn, mul_one]
  rw [h1, h2, h3]

lemma Fz_contour_shift (t : ℝ) (z : ℤ) (h : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, Fz t z (x : ℂ) =
      ∫ x in (-Real.pi)..Real.pi, Fz t z ((x : ℂ) + (h : ℂ) * Complex.I) := by
  let z0 : ℂ := ((-Real.pi : ℝ) : ℂ) + 0 * Complex.I
  let w0 : ℂ := ((Real.pi : ℝ) : ℂ) + (h : ℂ) * Complex.I
  have hdiff : Differentiable ℂ (Fz t z) := by
    unfold Fz
    fun_prop
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn (Fz t z) z0 w0 hdiff.differentiableOn
  -- simplify z0,w0
  have hre1 : z0.re = -Real.pi := by simp [z0]
  have hre2 : w0.re = Real.pi := by simp [w0]
  have him1 : z0.im = 0 := by simp [z0]
  have him2 : w0.im = h := by simp [w0]
  simp at hrect
  rw [hre1, hre2, him1, him2] at hrect
  have hvert : (∫ y in (0 : ℝ)..h, Fz t z (((Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y in (0 : ℝ)..h, Fz t z (((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y _
    change Fz t z (((Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      Fz t z (((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    have hpeq : ((Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        (((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) := by
      push_cast
      ring
    rw [hpeq]
    exact Fz_periodic t z (((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  rw [hvert] at hrect
  have h' : (∫ x in (-Real.pi)..Real.pi, Fz t z (x : ℂ)) -
      (∫ x in (-Real.pi)..Real.pi, Fz t z ((x : ℂ) + (h : ℂ) * Complex.I)) = 0 := by
    simpa using hrect
  exact sub_eq_zero.mp h'

lemma exp_shift_re (x h : ℝ) :
    (Complex.exp ((((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I))).re =
      Real.exp (-h) * Real.cos x := by
  have harg : (((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I) =
      (x : ℂ) * Complex.I + (-(h : ℂ)) := by
    rw [add_mul, mul_assoc, Complex.I_mul_I]
    ring
  rw [harg, Complex.exp_add]
  have h2 : Complex.exp (-(h : ℂ)) = ((Real.exp (-h) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [h2, Complex.mul_re]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma exp_neg_shift_re (x h : ℝ) :
    (Complex.exp ((-((x : ℂ) + (h : ℂ) * Complex.I)) * Complex.I)).re =
      Real.exp h * Real.cos x := by
  have harg : (-((x : ℂ) + (h : ℂ) * Complex.I)) * Complex.I =
      (((-x : ℝ) : ℂ) * Complex.I + (h : ℂ)) := by
    calc
      (-((x : ℂ) + (h : ℂ) * Complex.I)) * Complex.I =
          -(((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I) := by ring
      _ = -((x : ℂ) * Complex.I + (-(h : ℂ))) := by
        rw [add_mul, mul_assoc, Complex.I_mul_I]; ring
      _ = ((-x : ℝ) : ℂ) * Complex.I + (h : ℂ) := by push_cast; ring
  rw [harg, Complex.exp_add]
  rw [show Complex.exp (h : ℂ) = ((Real.exp h : ℝ) : ℂ) by
    rw [← Complex.ofReal_exp]]
  rw [Complex.mul_re]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [Real.cos_neg]
  ring

lemma Fz_shift_re_components (t : ℝ) (x h : ℝ) :
    (((-t : ℂ) * (2 - Complex.exp ((((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I)) -
        Complex.exp ((-((x : ℂ) + (h : ℂ) * Complex.I)) * Complex.I))).re) =
      -t * (2 - 2 * Real.cosh h * Real.cos x) := by
  have hre1 := exp_shift_re x h
  have hre2 := exp_neg_shift_re x h
  rw [Complex.mul_re]
  have hsub : (2 - Complex.exp ((((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I)) -
      Complex.exp ((-((x : ℂ) + (h : ℂ) * Complex.I)) * Complex.I)).re =
      2 - Real.exp (-h) * Real.cos x - Real.exp h * Real.cos x := by
    simp only [Complex.sub_re, Complex.re_ofNat, hre1, hre2]
  rw [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    hsub]
  have hcosh : Real.exp (-h) + Real.exp h = 2 * Real.cosh h := by
    rw [show Real.exp (-h) + Real.exp h = Real.exp h + Real.exp (-h) by ring]
    rw [Real.cosh_eq h]
    ring
  rw [show 2 - Real.exp (-h) * Real.cos x - Real.exp h * Real.cos x =
      2 - 2 * Real.cosh h * Real.cos x by
    rw [← hcosh]; ring]
  ring

lemma Fz_shift_norm_eq (t : ℝ) (n : ℕ) (x h : ℝ) :
    ‖Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)‖ =
      Real.exp (-t * (2 - 2 * Real.cosh h * Real.cos x) + (n : ℝ) * h) := by
  unfold Fz
  rw [Complex.norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hfirst : (((-t : ℂ) * (2 - Complex.exp ((((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I)) -
      Complex.exp ((-((x : ℂ) + (h : ℂ) * Complex.I)) * Complex.I))).re) =
      -t * (2 - 2 * Real.cosh h * Real.cos x) :=
    Fz_shift_re_components t x h
  have hsecond : (-((n : ℤ) : ℂ) * ((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I).re =
      (n : ℝ) * h := by
    have harg : (-((n : ℤ) : ℂ) * ((x : ℂ) + (h : ℂ) * Complex.I) * Complex.I) =
        (((-(n : ℝ) * x : ℝ) : ℂ) * Complex.I + ((n : ℝ) * h : ℝ)) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [harg]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  rw [hfirst, hsecond, ← Real.exp_add]

lemma one_sub_cos_ge {x : ℝ} (hx : |x| ≤ Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have h' : (2 / Real.pi ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by linarith
  convert h' using 1
  ring

lemma heat1_abs_le_contour_exp (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (h : ℝ) :
    |heat1 t (n : ℤ)| ≤ Real.exp (2 * t * (Real.cosh h - 1) + (n : ℝ) * h) := by
  have hre := heat1_eq_re_integral t (n : ℤ)
  have hshift := Fz_contour_shift t (n : ℤ) h
  let I : ℂ := ∫ x in (-Real.pi)..Real.pi,
    Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)
  let C : ℝ := Real.exp (2 * t * (Real.cosh h - 1) + (n : ℝ) * h)
  have hC : 0 < C := Real.exp_pos _
  have hstep : |heat1 t (n : ℤ)| ≤ (1 / (2 * Real.pi)) * ‖I‖ := by
    have hI : heat1 t (n : ℤ) = (1 / (2 * Real.pi)) * I.re := by
      rw [hre]
      congr 1
      exact congrArg Complex.re hshift
    rw [hI]
    calc
      |1 / (2 * Real.pi) * I.re| = 1 / (2 * Real.pi) * |I.re| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ 1 / (2 * Real.pi) * ‖I‖ := by
        gcongr
        exact Complex.abs_re_le_norm I
  have hbound : ∀ x ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ C := by
    intro x hx
    have hxmem : -Real.pi < x ∧ x ≤ Real.pi := by
      rcases (Set.mem_uIoc.mp hx) with h | h
      · exact h
      · exfalso; linarith [h.1, h.2, Real.pi_pos]
    have hxabs : |x| ≤ Real.pi := by
      rw [abs_le]
      exact ⟨by linarith [hxmem.1], hxmem.2⟩
    rw [Fz_shift_norm_eq]
    dsimp [C]
    rw [Real.exp_le_exp]
    have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
    have hcosh : 1 ≤ Real.cosh h := Real.one_le_cosh h
    have hmul : Real.cosh h * Real.cos x ≤ Real.cosh h * 1 :=
      mul_le_mul_of_nonneg_left hcos (Real.cosh_pos h).le
    have hinner : 2 - 2 * Real.cosh h * Real.cos x ≥ 2 - 2 * Real.cosh h := by linarith
    have htm : t * (2 - 2 * Real.cosh h * Real.cos x) ≥ t * (2 - 2 * Real.cosh h) :=
      mul_le_mul_of_nonneg_left hinner ht
    nlinarith
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)) hbound
  have h2pi : |Real.pi + Real.pi| = 2 * Real.pi := by
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]
  have hle : ‖I‖ ≤ C * (2 * Real.pi) := by
    dsimp [I]
    simpa [h2pi] using hnorm
  have hfinal : (1 / (2 * Real.pi)) * ‖I‖ ≤ C := by
    have hpi : 0 < 2 * Real.pi := by positivity
    calc
      (1 / (2 * Real.pi)) * ‖I‖ ≤ (1 / (2 * Real.pi)) * (C * (2 * Real.pi)) := by
        gcongr
      _ = C := by field_simp
  exact hstep.trans hfinal

lemma cosh_le_one_plus_sq {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x ≤ 1 + x ^ 2 := by
  have hle := Real.cosh_le_exp_half_sq x
  have hx2 : x ^ 2 ≤ 1 := by
    have h := abs_le.mp hx
    nlinarith
  have ht : |x ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hb := Real.exp_bound (x := x ^ 2 / 2) ht (n := 1) (by norm_num)
  have hb' : |Real.exp (x ^ 2 / 2) - 1| ≤ x ^ 2 := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] using hb
  have hexp_le : Real.exp (x ^ 2 / 2) ≤ 1 + x ^ 2 := by
    have := (abs_le.mp hb').2
    linarith
  linarith

lemma heat1_abs_le_gauss (t : ℝ) (ht : 0 < t) (n : ℕ) (h : ℝ) :
    |heat1 t (n : ℤ)| ≤
      Real.exp (2 * t * (Real.cosh h - 1) + (n : ℝ) * h) / Real.sqrt t := by
  have hre := heat1_eq_re_integral t (n : ℤ)
  have hshift := Fz_contour_shift t (n : ℤ) h
  let I : ℂ := ∫ x in (-Real.pi)..Real.pi,
    Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)
  let A : ℝ := 2 * t * (Real.cosh h - 1) + (n : ℝ) * h
  let a : ℝ := 4 * t * Real.cosh h / Real.pi ^ 2
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hstep : |heat1 t (n : ℤ)| ≤ (1 / (2 * Real.pi)) * ‖I‖ := by
    have hI : heat1 t (n : ℤ) = (1 / (2 * Real.pi)) * I.re := by
      rw [hre]
      congr 1
      exact congrArg Complex.re hshift
    rw [hI]
    calc
      |1 / (2 * Real.pi) * I.re| = 1 / (2 * Real.pi) * |I.re| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ 1 / (2 * Real.pi) * ‖I‖ := by
        gcongr
        exact Complex.abs_re_le_norm I
  have hpoint : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      ‖Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤
        Real.exp A * Real.exp (-a * x ^ 2) := by
    intro x hx
    have hxabs : |x| ≤ Real.pi := by
      rw [abs_le]
      exact ⟨hx.1, hx.2⟩
    rw [Fz_shift_norm_eq]
    have h2 : 0 ≤ 2 * t * Real.cosh h := by
      have := Real.cosh_pos h
      positivity
    have h1 := one_sub_cos_ge hxabs
    have hm := mul_le_mul_of_nonneg_left h1 h2
    have hexp_le : -t * (2 - 2 * Real.cosh h * Real.cos x) + (n : ℝ) * h ≤
        A + (-a * x ^ 2) := by
      dsimp [A, a]
      have hrew : -t * (2 - 2 * Real.cosh h * Real.cos x) =
          2 * t * (Real.cosh h - 1) - 2 * t * Real.cosh h * (1 - Real.cos x) := by ring
      rw [hrew]
      have hcalc : 2 * t * Real.cosh h * (2 * x ^ 2 / Real.pi ^ 2) =
          4 * t * Real.cosh h / Real.pi ^ 2 * x ^ 2 := by ring
      nlinarith
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_le
  have hint_norm : IntervalIntegrable
      (fun x : ℝ => ‖Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)‖) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    unfold Fz
    fun_prop
  have hint_gauss : IntervalIntegrable (fun x : ℝ => Real.exp A * Real.exp (-a * x ^ 2))
      volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hmono : (∫ x in (-Real.pi)..Real.pi,
        ‖Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)‖) ≤
      ∫ x in (-Real.pi)..Real.pi, Real.exp A * Real.exp (-a * x ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_norm hint_gauss
    intro x hx
    exact hpoint x hx
  have hI_le : ‖I‖ ≤ Real.exp A * ∫ x in (-Real.pi)..Real.pi, Real.exp (-a * x ^ 2) := by
    dsimp [I]
    calc
      ‖∫ x in (-Real.pi)..Real.pi,
          Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤
        ∫ x in (-Real.pi)..Real.pi,
          ‖Fz t (n : ℤ) ((x : ℂ) + (h : ℂ) * Complex.I)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
      _ ≤ ∫ x in (-Real.pi)..Real.pi, Real.exp A * Real.exp (-a * x ^ 2) := hmono
      _ = Real.exp A * ∫ x in (-Real.pi)..Real.pi, Real.exp (-a * x ^ 2) := by
        rw [intervalIntegral.integral_const_mul]
  have hint_le_full : (∫ x in (-Real.pi)..Real.pi, Real.exp (-a * x ^ 2)) ≤
      ∫ x : ℝ, Real.exp (-a * x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq ha)
      (ae_of_all _ fun x => (Real.exp_pos _).le)
  have hgauss_val : (∫ x : ℝ, Real.exp (-a * x ^ 2)) = Real.sqrt (Real.pi / a) :=
    integral_gaussian a
  have hsqrt_le : Real.sqrt (Real.pi / a) ≤ 2 * Real.pi / Real.sqrt t := by
    have hpow : Real.pi / a ≤ (2 * Real.pi / Real.sqrt t) ^ 2 := by
      have htpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hcosh : 1 ≤ Real.cosh h := Real.one_le_cosh h
      rw [div_pow, Real.sq_sqrt ht.le]
      rw [div_le_div_iff₀ ha (by positivity : 0 < t)]
      have ha' : a = 4 * t * Real.cosh h / Real.pi ^ 2 := rfl
      rw [ha']
      have hrhs : (2 * Real.pi) ^ 2 * (4 * t * Real.cosh h / Real.pi ^ 2) =
          16 * t * Real.cosh h := by
        field_simp
        norm_num
      rw [hrhs]
      have hpi16 : Real.pi ≤ 16 * Real.cosh h := by
        nlinarith [Real.pi_pos, Real.pi_lt_four, hcosh]
      nlinarith [ht]
    have hsqrtrhs : Real.sqrt ((2 * Real.pi / Real.sqrt t) ^ 2) = 2 * Real.pi / Real.sqrt t := by
      rw [Real.sqrt_sq (by positivity)]
    calc
      Real.sqrt (Real.pi / a) ≤ Real.sqrt ((2 * Real.pi / Real.sqrt t) ^ 2) :=
        Real.sqrt_le_sqrt hpow
      _ = 2 * Real.pi / Real.sqrt t := hsqrtrhs
  have hfinal : |heat1 t (n : ℤ)| ≤
      Real.exp A / Real.sqrt t := by
    have htpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hpi : 0 < 2 * Real.pi := by positivity
    calc
      |heat1 t (n : ℤ)| ≤ (1 / (2 * Real.pi)) * ‖I‖ := hstep
      _ ≤ (1 / (2 * Real.pi)) * (Real.exp A *
          ∫ x in (-Real.pi)..Real.pi, Real.exp (-a * x ^ 2)) := by gcongr
      _ ≤ (1 / (2 * Real.pi)) * (Real.exp A * Real.sqrt (Real.pi / a)) := by
        gcongr
        calc
          (∫ x in (-Real.pi)..Real.pi, Real.exp (-a * x ^ 2)) ≤
              ∫ x : ℝ, Real.exp (-a * x ^ 2) := hint_le_full
          _ = Real.sqrt (Real.pi / a) := hgauss_val
      _ ≤ (1 / (2 * Real.pi)) * (Real.exp A * (2 * Real.pi / Real.sqrt t)) := by gcongr
      _ = Real.exp A / Real.sqrt t := by field_simp
  simpa [A] using hfinal

lemma heat1_gauss_bound (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : (n : ℝ) ≤ 4 * t) :
    |heat1 t (n : ℤ)| ≤ Real.exp (-(n : ℝ) ^ 2 / (8 * t)) / Real.sqrt t := by
  let θ : ℝ := (n : ℝ) / (4 * t)
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθ1 : |θ| ≤ 1 := by
    rw [abs_of_nonneg hθ0]
    dsimp [θ]
    rw [div_le_one (by positivity)]
    linarith
  have hcosh := cosh_le_one_plus_sq hθ1
  have hbound := heat1_abs_le_gauss t ht n (-θ)
  have hexp : 2 * t * (Real.cosh (-θ) - 1) + (n : ℝ) * (-θ) ≤
      -(n : ℝ) ^ 2 / (8 * t) := by
    rw [Real.cosh_neg]
    have h1 : Real.cosh θ - 1 ≤ θ ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * t)
    have hθsq : 2 * t * θ ^ 2 = (n : ℝ) ^ 2 / (8 * t) := by
      dsimp [θ]
      field_simp
      ring
    have hlin : (n : ℝ) * (-θ) = -(n : ℝ) ^ 2 / (4 * t) := by
      dsimp [θ]
      field_simp
    have hdouble : -(n : ℝ) ^ 2 / (4 * t) = 2 * (-(n : ℝ) ^ 2 / (8 * t)) := by
      field_simp
      ring
    have hm' : 2 * t * (Real.cosh θ - 1) ≤ (n : ℝ) ^ 2 / (8 * t) := by linarith
    have hsum_le : 2 * t * (Real.cosh θ - 1) + (n : ℝ) * (-θ) ≤
        (n : ℝ) ^ 2 / (8 * t) + (-(n : ℝ) ^ 2 / (4 * t)) := by
      rw [hlin]
      linarith [hm']
    have halg : (n : ℝ) ^ 2 / (8 * t) + (-(n : ℝ) ^ 2 / (4 * t)) =
        -(n : ℝ) ^ 2 / (8 * t) := by
      field_simp
      ring
    rw [halg] at hsum_le
    exact hsum_le
  calc
    |heat1 t (n : ℤ)| ≤
        Real.exp (2 * t * (Real.cosh (-θ) - 1) + (n : ℝ) * (-θ)) / Real.sqrt t := hbound
    _ ≤ Real.exp (-(n : ℝ) ^ 2 / (8 * t)) / Real.sqrt t := by
      gcongr

lemma heat1_small_t_bound {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : t < (n : ℝ) / 4) :
    |heat1 t (n : ℤ)| ≤ Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) := by
  have hbound := heat1_abs_le_contour_exp t ht.le n (-(1 / 2 : ℝ))
  have hcosh : Real.cosh (-(1 / 2 : ℝ)) ≤ 1 + (1 / 2 : ℝ) ^ 2 := by
    have h := cosh_le_one_plus_sq (x := -(1 / 2 : ℝ)) (by norm_num [abs_neg])
    norm_num at h ⊢
    exact h
  have hexp : 2 * t * (Real.cosh (-(1 / 2 : ℝ)) - 1) + (n : ℝ) * (-(1 / 2 : ℝ)) ≤
      -(3 / 8 : ℝ) * (n : ℝ) := by
    have h1 : Real.cosh (-(1 / 2 : ℝ)) - 1 ≤ (1 / 4 : ℝ) := by
      norm_num at hcosh ⊢
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * t)
    have h2 : 2 * t * (1 / 4 : ℝ) = t / 2 := by ring
    have h3 : t / 2 < (n : ℝ) / 8 := by linarith
    linarith
  calc
    |heat1 t (n : ℤ)| ≤
        Real.exp (2 * t * (Real.cosh (-(1 / 2 : ℝ)) - 1) + (n : ℝ) * (-(1 / 2 : ℝ))) := hbound
    _ ≤ Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr hexp

lemma integral_exp_neg_sq_cos (u : ℝ) :
    (∫ x : ℝ, Real.exp (-(x ^ 2)) * Real.cos (u * x)) =
      Real.sqrt Real.pi * Real.exp (-(u ^ 2) / 4) := by
  let fC : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2)
  have hint : Integrable fC volume := by
    have h := integrable_cexp_quadratic (b := (1 : ℂ)) (by simp)
      (Complex.I * (u : ℂ)) 0
    convert h using 1
    ext x
    dsimp [fC]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hcomplex := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (u : ℂ)
  have hleft : (∫ x : ℝ, (fC x).re) = (∫ x : ℝ, fC x).re := integral_re hint
  have hpoint : ∀ x : ℝ, (fC x).re = Real.exp (-(x ^ 2)) * Real.cos (u * x) := by
    intro x
    dsimp [fC]
    have harg : Complex.I * (u : ℂ) * (x : ℂ) = (((u * x : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [harg]
    have h2 : Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-(x ^ 2)) : ℝ) : ℂ) := by
      rw [show -(1 : ℂ) * (x : ℂ) ^ 2 = ((-(x ^ 2) : ℝ) : ℂ) by push_cast; ring]
      rw [← Complex.ofReal_exp]
    rw [h2, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrhs : ((↑Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(u : ℂ) ^ 2 / (4 * 1))).re =
      Real.sqrt Real.pi * Real.exp (-(u ^ 2) / 4) := by
    have hcoeff : ((↑Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ)) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [div_one]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-(u : ℂ) ^ 2 / (4 * 1)) =
        ((Real.exp (-(u ^ 2) / 4) : ℝ) : ℂ) := by
      rw [show -(u : ℂ) ^ 2 / (4 * 1) = ((-(u ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring]
      rw [← Complex.ofReal_exp]
    rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hexp]
    rw [Complex.ofReal_re, Complex.ofReal_im]
    ring
  calc
    (∫ x : ℝ, Real.exp (-(x ^ 2)) * Real.cos (u * x)) =
        ∫ x : ℝ, (fC x).re := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (hpoint x).symm
    _ = (∫ x : ℝ, fC x).re := hleft
    _ = ((↑Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(u : ℂ) ^ 2 / (4 * 1))).re := by rw [hcomplex]
    _ = Real.sqrt Real.pi * Real.exp (-(u ^ 2) / 4) := hrhs

lemma sqrt_mul_heat1_eq_interval (t : ℝ) (ht : 0 < t) (z : ℤ) :
    Real.sqrt t * heat1 t z =
      (1 / (2 * Real.pi)) *
        ∫ s in (-Real.pi * Real.sqrt t)..(Real.pi * Real.sqrt t),
          Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) *
            Real.cos ((z : ℝ) * (s / Real.sqrt t)) := by
  let r : ℝ := Real.sqrt t
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  let f : ℝ → ℝ := fun x =>
    Real.exp (-t * (2 - 2 * Real.cos x)) * Real.cos ((z : ℝ) * x)
  have hcomp : (∫ s in (-Real.pi * r)..(Real.pi * r), f (s / r)) =
      r * ∫ x in (-Real.pi)..Real.pi, f x := by
    have h := intervalIntegral.integral_comp_div (f := f)
      (a := -Real.pi * r) (b := Real.pi * r) (c := r) hr
    have h1 : -Real.pi * r / r = -Real.pi := by field_simp
    have h2 : Real.pi * r / r = Real.pi := by field_simp
    rw [h, h1, h2]
    simp [smul_eq_mul]
  have hdef : heat1 t z = (1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, f x := rfl
  calc
    Real.sqrt t * heat1 t z = (1 / (2 * Real.pi)) * r *
        ∫ x in (-Real.pi)..Real.pi, f x := by
      rw [hdef]
      dsimp only [r]
      ring
    _ = (1 / (2 * Real.pi)) * (r * ∫ x in (-Real.pi)..Real.pi, f x) := by ring
    _ = (1 / (2 * Real.pi)) * ∫ s in (-Real.pi * r)..(Real.pi * r), f (s / r) := by
      rw [hcomp]
    _ = (1 / (2 * Real.pi)) *
        ∫ s in (-Real.pi * Real.sqrt t)..(Real.pi * Real.sqrt t),
          Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) *
            Real.cos ((z : ℝ) * (s / Real.sqrt t)) := by
      rfl

def heatStep (t : ℝ) (z : ℤ) (s : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (-Real.pi * Real.sqrt t) (Real.pi * Real.sqrt t))
    (fun s => Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) *
      Real.cos ((z : ℝ) * (s / Real.sqrt t))) s

lemma sqrt_mul_heat1_eq_integral (t : ℝ) (ht : 0 < t) (z : ℤ) :
    Real.sqrt t * heat1 t z = (1 / (2 * Real.pi)) * ∫ s : ℝ, heatStep t z s := by
  rw [sqrt_mul_heat1_eq_interval t ht z]
  congr 1
  rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, Real.sqrt_nonneg t])]
  rw [← integral_indicator measurableSet_Ioc]
  rfl

lemma tendsto_scaled_exponent (s : ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => t n * (2 - 2 * Real.cos (s / Real.sqrt (t n))))
      atTop (𝓝 (s ^ 2)) := by
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ |s / Real.sqrt (t n)| ≤ 1 := by
    filter_upwards [ht.eventually (eventually_ge_atTop (max 1 (s ^ 2)))] with n hn
    have htpos : 0 < t n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hn)
    refine ⟨htpos, ?_⟩
    have hs_le : |s| ≤ Real.sqrt (t n) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have := le_trans (le_max_right 1 (s ^ 2)) hn
      simpa [sq_abs] using this
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr htpos)]
    exact div_le_one_of_le₀ hs_le (Real.sqrt_nonneg _)
  have hbound : ∀ᶠ n in atTop,
      |t n * (2 - 2 * Real.cos (s / Real.sqrt (t n))) - s ^ 2| ≤
        (5 / 48 : ℝ) * s ^ 4 / t n := by
    filter_upwards [hev] with n hn
    rcases hn with ⟨htpos, hxabs⟩
    let x : ℝ := s / Real.sqrt (t n)
    have hsqrt_sq : Real.sqrt (t n) ^ 2 = t n := Real.sq_sqrt htpos.le
    have hsx : t n * x ^ 2 = s ^ 2 := by
      dsimp [x]
      rw [div_pow, hsqrt_sq]
      field_simp
    have hmain : t n * (2 - 2 * Real.cos x) - s ^ 2 =
        -(2 * t n) * (Real.cos x - (1 - x ^ 2 / 2)) := by
      rw [← hsx]
      ring
    rw [hmain, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * t n)]
    have hcos := Real.cos_bound (x := x) hxabs
    have hm := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * t n)
    calc
      2 * t n * |Real.cos x - (1 - x ^ 2 / 2)| ≤
          2 * t n * (|x| ^ 4 * (5 / 96)) := hm
      _ = (5 / 48 : ℝ) * s ^ 4 / t n := by
        have habs4 : |s / Real.sqrt (t n)| ^ 4 = s ^ 4 / (t n) ^ 2 := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr htpos), div_pow]
          have h4 : |s| ^ 4 = s ^ 4 := by
            calc
              |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
              _ = (s ^ 2) ^ 2 := by rw [sq_abs]
              _ = s ^ 4 := by ring
          have hsqrt4 : Real.sqrt (t n) ^ 4 = (t n) ^ 2 := by
            calc
              Real.sqrt (t n) ^ 4 = (Real.sqrt (t n) ^ 2) ^ 2 := by ring
              _ = (t n) ^ 2 := by rw [hsqrt_sq]
          rw [h4, hsqrt4]
        rw [habs4]
        field_simp
        ring
  have hzero : Tendsto (fun n => (5 / 48 : ℝ) * s ^ 4 / t n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht
    have hmul := (tendsto_const_nhds (x := (5 / 48 : ℝ) * s ^ 4)).mul hinv
    simpa [div_eq_mul_inv] using hmul
  have habs : Tendsto (fun n => |t n * (2 - 2 * Real.cos (s / Real.sqrt (t n))) - s ^ 2|)
      atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hbound hzero
  have hdiff : Tendsto (fun n => t n * (2 - 2 * Real.cos (s / Real.sqrt (t n))) - s ^ 2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (fun n => |t n * (2 - 2 * Real.cos (s / Real.sqrt (t n))) - s ^ 2|)
      atTop (𝓝 0)
    exact habs
  have hsum := hdiff.add (tendsto_const_nhds (x := s ^ 2))
  simpa [sub_add_cancel] using hsum

lemma heatStep_norm_le (t : ℝ) (ht : 0 < t) (z : ℤ) (s : ℝ) :
    ‖heatStep t z s‖ ≤ Real.exp (-(4 / Real.pi ^ 2) * s ^ 2) := by
  unfold heatStep
  by_cases hs : s ∈ Set.Ioc (-Real.pi * Real.sqrt t) (Real.pi * Real.sqrt t)
  · rw [Set.indicator_of_mem hs]
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hxleft : -Real.pi < s / Real.sqrt t := by
      have h : (-Real.pi * Real.sqrt t) / Real.sqrt t < s / Real.sqrt t :=
        div_lt_div_of_pos_right hs.1 hsqrt_pos
      have h' : (-Real.pi * Real.sqrt t) / Real.sqrt t = -Real.pi := by field_simp
      linarith
    have hxright : s / Real.sqrt t ≤ Real.pi := by
      have h : s / Real.sqrt t ≤ (Real.pi * Real.sqrt t) / Real.sqrt t :=
        div_le_div_of_nonneg_right hs.2 hsqrt_pos.le
      have h' : (Real.pi * Real.sqrt t) / Real.sqrt t = Real.pi := by field_simp
      linarith
    have hxabs : |s / Real.sqrt t| ≤ Real.pi := by
      rw [abs_le]
      exact ⟨hxleft.le, hxright⟩
    have hcosine := one_sub_cos_ge hxabs
    have hexp_le : Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) ≤
        Real.exp (-(4 / Real.pi ^ 2) * s ^ 2) := by
      rw [Real.exp_le_exp]
      have hm := mul_le_mul_of_nonneg_left hcosine ht.le
      have hx2 : t * (s / Real.sqrt t) ^ 2 = s ^ 2 := by
        rw [div_pow, Real.sq_sqrt ht.le]
        field_simp
      have hrew : -t * (2 - 2 * Real.cos (s / Real.sqrt t)) =
          -(2 * t * (1 - Real.cos (s / Real.sqrt t))) := by ring
      rw [hrew]
      have hm2 : 2 * t * (2 * (s / Real.sqrt t) ^ 2 / Real.pi ^ 2) ≤
          2 * t * (1 - Real.cos (s / Real.sqrt t)) := by
        have h2 := mul_le_mul_of_nonneg_left hcosine (by positivity : 0 ≤ 2 * t)
        nlinarith
      have heq : 2 * t * (2 * (s / Real.sqrt t) ^ 2 / Real.pi ^ 2) =
          4 / Real.pi ^ 2 * s ^ 2 := by
        rw [← hx2]
        ring
      nlinarith
    calc
      ‖Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) *
          Real.cos ((z : ℝ) * (s / Real.sqrt t))‖ =
          Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) *
            |Real.cos ((z : ℝ) * (s / Real.sqrt t))| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
      _ = Real.exp (-t * (2 - 2 * Real.cos (s / Real.sqrt t))) := by ring
      _ ≤ Real.exp (-(4 / Real.pi ^ 2) * s ^ 2) := hexp_le
  · rw [Set.indicator_of_notMem hs]
    simp only [norm_zero]
    exact (Real.exp_pos _).le

lemma heatStep_local_limit {u : ℝ} {t : ℕ → ℝ} {z : ℕ → ℤ}
    (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun n => (z n : ℝ) / Real.sqrt (t n)) atTop (𝓝 u)) :
    Tendsto (fun n => ∫ s : ℝ, heatStep (t n) (z n) s) atTop
      (𝓝 (Real.sqrt Real.pi * Real.exp (-(u ^ 2) / 4))) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun s : ℝ => heatStep (t n) (z n) s) volume := by
    intro n
    apply Measurable.aestronglyMeasurable
    unfold heatStep
    apply Measurable.indicator
    · apply Continuous.measurable
      fun_prop
    · exact measurableSet_Ioc
  have hbound_int : Integrable (fun s : ℝ => Real.exp (-(4 / Real.pi ^ 2) * s ^ 2)) volume := by
    apply integrable_exp_neg_mul_sq
    positivity
  have hevpos : ∀ᶠ n in atTop, 0 < t n :=
    ht.eventually (eventually_gt_atTop 0)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ s ∂volume,
      ‖heatStep (t n) (z n) s‖ ≤ Real.exp (-(4 / Real.pi ^ 2) * s ^ 2) := by
    filter_upwards [hevpos] with n hn
    exact ae_of_all _ fun s => heatStep_norm_le (t n) hn (z n) s
  have hlim : ∀ᵐ s ∂volume,
      Tendsto (fun n => heatStep (t n) (z n) s) atTop
        (𝓝 (Real.exp (-(s ^ 2)) * Real.cos (u * s))) := by
    apply ae_of_all
    intro s
    let B : ℝ := 2 * (|s| + 1)
    have hevmem : ∀ᶠ n in atTop,
        s ∈ Set.Ioc (-Real.pi * Real.sqrt (t n)) (Real.pi * Real.sqrt (t n)) := by
      filter_upwards [ht.eventually (eventually_ge_atTop (max 1 (B ^ 2)))] with n hn
      have hB2 : B ^ 2 ≤ t n := le_trans (le_max_right _ _) hn
      have hsqrt_ge : B ≤ Real.sqrt (t n) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ B)]
        exact Real.sqrt_le_sqrt hB2
      have hpi1 : (1 : ℝ) ≤ Real.pi := le_of_lt (by nlinarith [Real.pi_gt_three])
      have hlt : |s| < Real.pi * Real.sqrt (t n) := by
        have hB : |s| < B := by dsimp [B]; linarith [abs_nonneg s]
        have hle : B ≤ Real.pi * Real.sqrt (t n) := by
          have hsqrt_nonneg : 0 ≤ Real.sqrt (t n) := Real.sqrt_nonneg _
          nlinarith
        linarith
      have hsabs := abs_lt.mp hlt
      have hleft : -Real.pi * Real.sqrt (t n) < s := by
        linarith [show -(Real.pi * Real.sqrt (t n)) = -Real.pi * Real.sqrt (t n) by ring,
          hsabs.1]
      exact ⟨hleft, hsabs.2.le⟩
    have htend_exp : Tendsto (fun n => -t n *
        (2 - 2 * Real.cos (s / Real.sqrt (t n)))) atTop (𝓝 (-(s ^ 2))) := by
      simpa only [neg_mul] using (tendsto_scaled_exponent s ht).neg
    have htend_cos : Tendsto (fun n => Real.cos ((z n : ℝ) * (s / Real.sqrt (t n))))
        atTop (𝓝 (Real.cos (u * s))) := by
      have harg_tend : Tendsto (fun n => (z n : ℝ) * (s / Real.sqrt (t n)))
          atTop (𝓝 (u * s)) := by
        refine (hz.mul_const s).congr' ?_
        filter_upwards with n
        ring
      exact (Real.continuous_cos.tendsto (u * s)).comp harg_tend
    have hraw : Tendsto (fun n => Real.exp (-t n *
        (2 - 2 * Real.cos (s / Real.sqrt (t n)))) *
        Real.cos ((z n : ℝ) * (s / Real.sqrt (t n)))) atTop
        (𝓝 (Real.exp (-(s ^ 2)) * Real.cos (u * s))) :=
      (Real.continuous_exp.tendsto (-(s ^ 2))).comp htend_exp |>.mul htend_cos
    refine hraw.congr' ?_
    filter_upwards [hevmem] with n hn
    unfold heatStep
    rw [Set.indicator_of_mem hn]
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (F := fun n s => heatStep (t n) (z n) s)
    (f := fun s => Real.exp (-(s ^ 2)) * Real.cos (u * s))
    (bound := fun s => Real.exp (-(4 / Real.pi ^ 2) * s ^ 2))
    (l := atTop)
    (Eventually.of_forall hmeas) hbound hbound_int hlim
  rwa [integral_exp_neg_sq_cos u] at hconv

lemma heat1_local_limit {u : ℝ} {t : ℕ → ℝ} {z : ℕ → ℤ}
    (htpos : ∀ᶠ n in atTop, 0 < t n) (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun n => (z n : ℝ) / Real.sqrt (t n)) atTop (𝓝 u)) :
    Tendsto (fun n => Real.sqrt (t n) * heat1 (t n) (z n)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * (Real.sqrt Real.pi * Real.exp (-(u ^ 2) / 4)))) := by
  have h := (heatStep_local_limit ht hz).const_mul (1 / (2 * Real.pi))
  refine h.congr' ?_
  filter_upwards [htpos] with n hn
  exact (sqrt_mul_heat1_eq_integral (t n) hn (z n)).symm

lemma heat1_abs_le_one (t : ℝ) (ht : 0 ≤ t) (z : ℤ) : |heat1 t z| ≤ 1 := by
  unfold heat1
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hbound : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ)‖ ≤ 1 := by
    intro θ hθ
    have hθmem : -Real.pi < θ ∧ θ ≤ Real.pi := by
      rcases (Set.mem_uIoc.mp hθ) with h | h
      · exact h
      · exfalso; linarith [h.1, h.2, Real.pi_pos]
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hexp_le : Real.exp (-t * (2 - 2 * Real.cos θ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ 2 - 2 * Real.cos θ := by linarith
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcosabs : |Real.cos ((z : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    calc
      Real.exp (-t * (2 - 2 * Real.cos θ)) * |Real.cos ((z : ℝ) * θ)| ≤
          1 * 1 := by
        exact mul_le_mul hexp_le hcosabs (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ : ℝ => Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ)) hbound
  have h2pi : |Real.pi + Real.pi| = 2 * Real.pi := by
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]
  have hle : ‖∫ θ in (-Real.pi)..Real.pi,
      Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ)‖ ≤ 2 * Real.pi := by
    simpa [h2pi] using hnorm
  have hle' : |∫ θ in (-Real.pi)..Real.pi,
      Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ)| ≤ 2 * Real.pi := by
    simpa [Real.norm_eq_abs] using hle
  have hpi : 0 < 2 * Real.pi := by positivity
  calc
    1 / (2 * Real.pi) * |∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ)| ≤
        1 / (2 * Real.pi) * (2 * Real.pi) := by gcongr
    _ = 1 := by field_simp

lemma scaled_heat_limit (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
        heat1 (((n : ℝ) ^ 2) * u) (n : ℤ) *
        (heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)) ^ 2) atTop
      (𝓝 ((1 / (8 * Real.pi * Real.sqrt Real.pi)) *
        (1 / (u * Real.sqrt u)) * Real.exp (-(1 / (4 * u))))) := by
  let tseq : ℕ → ℝ := fun n => ((n : ℝ) ^ 2) * u
  have ht_atTop : Tendsto tseq atTop atTop := by
    have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg (n : ℝ)]
    simpa [tseq, mul_comm] using hsq.atTop_mul_const hu
  have htpos : ∀ᶠ n in atTop, 0 < tseq n :=
    ht_atTop.eventually (eventually_gt_atTop 0)
  have hz_n : Tendsto (fun n : ℕ => (n : ℝ) / Real.sqrt (tseq n)) atTop
      (𝓝 (1 / Real.sqrt u)) := by
    refine (tendsto_const_nhds (x := 1 / Real.sqrt u)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    have hsqrt : Real.sqrt (tseq n) = (n : ℝ) * Real.sqrt u := by
      dsimp [tseq]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnpos.le]
    rw [hsqrt]
    field_simp
  have hz0 : Tendsto (fun n : ℕ => ((0 : ℤ) : ℝ) / Real.sqrt (tseq n)) atTop (𝓝 0) := by
    simp
  have h1 := heat1_local_limit htpos ht_atTop hz_n
  have h0 := heat1_local_limit htpos ht_atTop hz0
  have hexp_eq : -(1 / Real.sqrt u) ^ 2 / 4 = -(1 / (4 * u)) := by
    rw [one_div, inv_pow, Real.sq_sqrt hu.le]
    ring
  have h1' : Tendsto (fun n => Real.sqrt (tseq n) * heat1 (tseq n) (n : ℤ)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * (Real.sqrt Real.pi *
        Real.exp (-(1 / (4 * u)))))) := by
    rw [hexp_eq] at h1
    exact h1
  have h0' : Tendsto (fun n => Real.sqrt (tseq n) * heat1 (tseq n) (0 : ℤ)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * Real.sqrt Real.pi)) := by
    simpa using h0
  have hprod := h1'.mul (h0'.pow 2)
  have hlim_eq : ((1 / (2 * Real.pi)) * (Real.sqrt Real.pi * Real.exp (-(1 / (4 * u)))) *
        ((1 / (2 * Real.pi)) * Real.sqrt Real.pi) ^ 2) =
      (1 / (8 * Real.pi * Real.sqrt Real.pi)) * Real.exp (-(1 / (4 * u))) := by
    have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp
    rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring, hpi]
    ring
  rw [hlim_eq] at hprod
  have hmul := hprod.const_mul (1 / (u * Real.sqrt u))
  have hfinal : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      heat1 (tseq n) (n : ℤ) * (heat1 (tseq n) (0 : ℤ)) ^ 2) atTop
      (𝓝 ((1 / (u * Real.sqrt u)) *
        ((1 / (8 * Real.pi * Real.sqrt Real.pi)) * Real.exp (-(1 / (4 * u)))))) := by
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    have hsqrt : Real.sqrt (tseq n) = (n : ℝ) * Real.sqrt u := by
      dsimp [tseq]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnpos.le]
    dsimp only [tseq]
    rw [hsqrt]
    have hsqrtu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsqr_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
    field_simp [hnpos.ne', hsqrtu_pos.ne', hu.ne']
    rw [hsqr_u]
  simpa [tseq, mul_comm, mul_left_comm, mul_assoc] using hfinal

lemma scaled_heat_bound_large {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (hge : 1 ≤ 4 * (n : ℝ) * u) :
    |(n : ℝ) ^ 3 * heat1 (((n : ℝ) ^ 2) * u) (n : ℤ) *
        (heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)) ^ 2| ≤
      (1 / (u * Real.sqrt u)) * Real.exp (-(1 / (8 * u))) := by
  let t : ℝ := ((n : ℝ) ^ 2) * u
  have htpos : 0 < t := by
    dsimp [t]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrtu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsqrt_t : Real.sqrt t = (n : ℝ) * Real.sqrt u := by
    dsimp [t]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le]
  have hcond : (n : ℝ) ≤ 4 * t := by
    dsimp [t]
    nlinarith [hge, hnR]
  have hK := heat1_gauss_bound t htpos n hcond
  have hratio : (n : ℝ) ^ 2 / (8 * t) = 1 / (8 * u) := by
    dsimp [t]
    field_simp [hnR.ne', hu.ne']
  have hrat2 : -(n : ℝ) ^ 2 / (8 * t) = -(1 / (8 * u)) := by
    rw [show -(n : ℝ) ^ 2 / (8 * t) = -((n : ℝ) ^ 2 / (8 * t)) by ring, hratio]
  have hK' : |heat1 t (n : ℤ)| ≤
      Real.exp (-(1 / (8 * u))) / ((n : ℝ) * Real.sqrt u) := by
    rw [hsqrt_t, hrat2] at hK
    exact hK
  have hK0 : |heat1 t (0 : ℤ)| ≤ 1 / ((n : ℝ) * Real.sqrt u) := by
    have h0t : (0 : ℝ) ≤ 4 * t := by positivity
    have h := heat1_gauss_bound t htpos 0 (by simpa using h0t)
    rw [hsqrt_t] at h
    simpa using h
  calc
    |(n : ℝ) ^ 3 * heat1 t (n : ℤ) * (heat1 t (0 : ℤ)) ^ 2| =
        (n : ℝ) ^ 3 * |heat1 t (n : ℤ)| * |heat1 t (0 : ℤ)| ^ 2 := by
      dsimp [t]
      simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
    _ ≤ (n : ℝ) ^ 3 * (Real.exp (-(1 / (8 * u))) / ((n : ℝ) * Real.sqrt u)) *
        (1 / ((n : ℝ) * Real.sqrt u)) ^ 2 := by
      gcongr
    _ = (1 / (u * Real.sqrt u)) * Real.exp (-(1 / (8 * u))) := by
      have hden : 0 < (n : ℝ) * Real.sqrt u := by positivity
      have hsqr_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
      field_simp [hden.ne', hnR.ne', hsqrtu.ne', hu.ne']
      rw [hsqr_u]

lemma scaled_heat_bound_small {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (hsmall : u < 1 / (4 * (n : ℝ))) :
    |(n : ℝ) ^ 3 * heat1 (((n : ℝ) ^ 2) * u) (n : ℤ) *
        (heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)) ^ 2| ≤
      (n : ℝ) ^ 3 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) := by
  let t : ℝ := ((n : ℝ) ^ 2) * u
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have htpos : 0 < t := by
    dsimp [t]; positivity
  have ht_small : t < (n : ℝ) / 4 := by
    have h1 : u * (4 * (n : ℝ)) < 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mp hsmall
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    dsimp [t]
    nlinarith [hnR, h1]
  have hK := heat1_small_t_bound htpos n ht_small
  have hK0 := heat1_abs_le_one t htpos.le (0 : ℤ)
  calc
    |(n : ℝ) ^ 3 * heat1 t (n : ℤ) * (heat1 t (0 : ℤ)) ^ 2| =
        (n : ℝ) ^ 3 * |heat1 t (n : ℤ)| * |heat1 t (0 : ℤ)| ^ 2 := by
      dsimp [t]
      simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
    _ ≤ (n : ℝ) ^ 3 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) * 1 ^ 2 := by
      gcongr
    _ = (n : ℝ) ^ 3 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) := by ring

lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ← Real.rpow_natCast]
  rw [← Real.rpow_mul hx.le]
  norm_num
  rw [Real.rpow_neg hx.le, Real.rpow_one]

lemma integrableOn_inv32_exp_neg_div {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / u)))
      (Set.Ioi 0) volume := by
  let f : ℝ → ℝ := fun y => Real.exp (-c * y ^ 2)
  have hf : IntegrableOn f (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have hiff := (integrableOn_Ioi_comp_rpow_iff (f := f) (p := (-(1 / 2 : ℝ)))
    (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)).mpr hf
  have hcongr : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) *
      (u ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / u)))) (Set.Ioi 0) volume := by
    refine hiff.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    dsimp [f]
    rw [rpow_neg_half_sq hxpos]
    norm_num
    field_simp [hxpos.ne']
  have hmul : IntegrableOn (fun u : ℝ => 2 * ((1 / 2 : ℝ) *
      (u ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / u))))) (Set.Ioi 0) volume := by
    exact hcongr.const_mul 2
  refine hmul.congr_fun ?_ measurableSet_Ioi
  intro u _
  ring

lemma integral_inv32_exp_neg_div {c : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / u))) =
      Real.sqrt (Real.pi / c) := by
  let f : ℝ → ℝ := fun y => Real.exp (-c * y ^ 2)
  have hcomp := integral_comp_rpow_Ioi (g := f) (p := (-(1 / 2 : ℝ)))
    (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
      (|-(1 / 2 : ℝ)| * x ^ ((-(1 / 2 : ℝ)) - 1)) • f (x ^ (-(1 / 2 : ℝ)))) =
      ∫ x in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) *
        (x ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    dsimp [f]
    rw [rpow_neg_half_sq hxpos]
    norm_num
    field_simp [hxpos.ne']
  have hhalf : (∫ x in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) *
      (x ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / x)))) =
      (1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ),
        x ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / x)) := by
    rw [integral_const_mul]
  have hgauss : (∫ y in Set.Ioi (0 : ℝ), f y) = Real.sqrt (Real.pi / c) / 2 := by
    dsimp [f]
    exact integral_gaussian_Ioi c
  have hcpos : 0 < c := hc
  have h2 : (1 / 2 : ℝ) * (∫ x in Set.Ioi (0 : ℝ),
      x ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / x))) =
      Real.sqrt (Real.pi / c) / 2 := by
    rw [← hhalf, ← hcongr, hcomp, hgauss]
  linarith

lemma inv_mul_sqrt_eq_rpow {u : ℝ} (hu : 0 < u) :
    1 / (u * Real.sqrt u) = u ^ (-(3 / 2 : ℝ)) := by
  have hsqrt : Real.sqrt u = u ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow u
  have hprod : u * u ^ (1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one]
  rw [hsqrt, hprod, Real.rpow_neg hu.le]
  ring

def heatTailLimit (u : ℝ) : ℝ :=
  (1 / (8 * Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ))) *
    Real.exp (-(1 / (4 * u)))

def heatTailMajorant (u : ℝ) : ℝ :=
  u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * u)))


lemma continuousOn_heat1 (z : ℤ) :
    ContinuousOn (fun t : ℝ => heat1 t z) (Set.Ioi (0 : ℝ)) := by
  intro t0 ht0
  unfold heat1
  have hcont : ContinuousWithinAt
      (fun t : ℝ => ∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ))
      (Set.Ioi (0 : ℝ)) t0 := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fun t θ => Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ))
      (bound := fun _ => (1 : ℝ))
      (a := -Real.pi) (b := Real.pi) (s := Set.Ioi (0 : ℝ)) (x₀ := t0)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      apply Continuous.aestronglyMeasurable
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with t ht
      apply ae_of_all
      intro θ _
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hexp_le : Real.exp (-t * (2 - 2 * Real.cos θ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnonneg : 0 ≤ 2 - 2 * Real.cos θ := by linarith
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcosabs : |Real.cos ((z : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
      calc
        Real.exp (-t * (2 - 2 * Real.cos θ)) * |Real.cos ((z : ℝ) * θ)| ≤
            1 * 1 := mul_le_mul hexp_le hcosabs (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    · apply Eventually.of_forall
      intro θ _
      exact (Continuous.continuousWithinAt (by fun_prop : Continuous fun t : ℝ =>
        Real.exp (-t * (2 - 2 * Real.cos θ)) * Real.cos ((z : ℝ) * θ)))
  exact hcont.const_mul (1 / (2 * Real.pi))


def scaledHeat (n : ℕ) (u : ℝ) : ℝ :=
  (n : ℝ) ^ 3 * heat1 (((n : ℝ) ^ 2) * u) (n : ℤ) *
    (heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)) ^ 2

lemma continuousOn_scaledHeat (n : ℕ) (hn : 0 < n) :
    ContinuousOn (scaledHeat n) (Set.Ioi (0 : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmap : Set.MapsTo (fun u : ℝ => ((n : ℝ) ^ 2) * u)
      (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    intro u hu
    exact mul_pos (by positivity : 0 < (n : ℝ) ^ 2) hu
  have hcont1 : ContinuousOn
      (fun u : ℝ => heat1 (((n : ℝ) ^ 2) * u) (n : ℤ)) (Set.Ioi (0 : ℝ)) :=
    (continuousOn_heat1 (n : ℤ)).comp
      ((by fun_prop : Continuous fun u : ℝ => ((n : ℝ) ^ 2) * u).continuousOn) hmap
  have hcont0 : ContinuousOn
      (fun u : ℝ => heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)) (Set.Ioi (0 : ℝ)) :=
    (continuousOn_heat1 (0 : ℤ)).comp
      ((by fun_prop : Continuous fun u : ℝ => ((n : ℝ) ^ 2) * u).continuousOn) hmap
  have hpow : ContinuousOn
      (fun u : ℝ => (heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)) ^ 2) (Set.Ioi (0 : ℝ)) := by
    have h := hcont0.mul hcont0
    convert h using 1
    ext u
    change heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ) ^ 2 =
      heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ) * heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)
    ring
  exact (continuousOn_const.mul hcont1).mul hpow

lemma scaledHeat_eq_abs_bound_large {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (hge : 1 ≤ 4 * (n : ℝ) * u) :
    |scaledHeat n u| ≤ heatTailMajorant u := by
  have h := scaled_heat_bound_large hu hn hge
  have heq : (1 / (u * Real.sqrt u)) * Real.exp (-(1 / (8 * u))) =
      heatTailMajorant u := by
    unfold heatTailMajorant
    rw [inv_mul_sqrt_eq_rpow hu]
  rw [← heq]
  exact h

lemma scaledHeat_eq_abs_bound_small {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (hsmall : u < 1 / (4 * (n : ℝ))) :
    |scaledHeat n u| ≤ (n : ℝ) ^ 3 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) :=
  scaled_heat_bound_small hu hn hsmall

lemma tendsto_scaled_heat_tail (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
        heat1 (((n : ℝ) ^ 2) * u) (n : ℤ) *
        (heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)) ^ 2) atTop
      (𝓝 (heatTailLimit u)) := by
  have h := scaled_heat_limit u hu
  have hlim : (1 / (8 * Real.pi * Real.sqrt Real.pi)) *
        (1 / (u * Real.sqrt u)) * Real.exp (-(1 / (4 * u))) =
      heatTailLimit u := by
    unfold heatTailLimit
    rw [inv_mul_sqrt_eq_rpow hu]
  rw [hlim] at h
  exact h

lemma integrableOn_heatTailMajorant :
    IntegrableOn heatTailMajorant (Set.Ioi (0 : ℝ)) volume := by
  have h : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * u))))
      (Set.Ioi (0 : ℝ)) volume := by
    have h0 := integrableOn_inv32_exp_neg_div (c := (1 / 8 : ℝ)) (by norm_num)
    refine h0.congr_fun ?_ measurableSet_Ioi
    intro u hu
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    field_simp [hu0]
  exact h

lemma integrableOn_heatTailLimit :
    IntegrableOn heatTailLimit (Set.Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun u => u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * u)))
  have hg : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have h0 := integrableOn_inv32_exp_neg_div (c := (1 / 4 : ℝ)) (by norm_num)
    refine h0.congr_fun ?_ measurableSet_Ioi
    intro u hu
    dsimp [g]
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    field_simp [hu0]
  have h : IntegrableOn (fun u : ℝ => (1 / (8 * Real.pi * Real.sqrt Real.pi)) * g u)
      (Set.Ioi (0 : ℝ)) volume := by
    exact hg.const_mul (1 / (8 * Real.pi * Real.sqrt Real.pi))
  refine h.congr_fun ?_ measurableSet_Ioi
  intro u _
  dsimp [g, heatTailLimit]
  ring

lemma integral_heatTailLimit :
    (∫ u in Set.Ioi (0 : ℝ), heatTailLimit u) = 1 / (4 * Real.pi) := by
  let C : ℝ := 1 / (8 * Real.pi * Real.sqrt Real.pi)
  let g : ℝ → ℝ := fun u => u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * u)))
  have hconst : (∫ u in Set.Ioi (0 : ℝ), heatTailLimit u) =
      C * ∫ u in Set.Ioi (0 : ℝ), g u := by
    have hfun : heatTailLimit = fun u => C * g u := by
      funext u
      unfold heatTailLimit
      dsimp [C, g]
      ring
    rw [hfun, integral_const_mul]
  have hg : (∫ u in Set.Ioi (0 : ℝ), g u) = Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by
    dsimp [g]
    have hcongr : (∫ u in Set.Ioi (0 : ℝ),
        u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * u)))) =
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (-(3 / 2 : ℝ)) * Real.exp (-((1 / 4 : ℝ) / u)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      field_simp [hu0]
    rw [hcongr]
    exact integral_inv32_exp_neg_div (c := (1 / 4 : ℝ)) (by norm_num)
  rw [hconst, hg]
  have hsqrt : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hsqrt]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  dsimp [C]
  field_simp [Real.pi_pos.ne', hpi]
  norm_num


lemma heatTailLimit_abs_le_majorant {u : ℝ} (hu : 0 < u) :
    |heatTailLimit u| ≤ heatTailMajorant u := by
  have hrpow : 0 ≤ u ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hu.le _
  have hCnonneg : 0 ≤ 1 / (8 * Real.pi * Real.sqrt Real.pi) := by positivity
  have hC1 : 1 / (8 * Real.pi * Real.sqrt Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsq : 1 ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    nlinarith [Real.pi_gt_three, Real.sqrt_pos.mpr Real.pi_pos]
  have hexp : Real.exp (-(1 / (4 * u))) ≤ Real.exp (-(1 / (8 * u))) := by
    rw [Real.exp_le_exp]
    have h1 : 1 / (8 * u) ≤ 1 / (4 * u) := by
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith [hu]
    linarith
  unfold heatTailLimit heatTailMajorant
  rw [abs_of_nonneg (by positivity)]
  calc
    (1 / (8 * Real.pi * Real.sqrt Real.pi)) * u ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(1 / (4 * u))) =
      (1 / (8 * Real.pi * Real.sqrt Real.pi)) *
        (u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * u)))) := by ring
    _ ≤ 1 * (u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * u)))) := by gcongr
    _ = u ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * u))) := by ring

lemma integrableOn_scaledHeat (n : ℕ) (hn : 0 < n) :
    IntegrableOn (scaledHeat n) (Set.Ioi (0 : ℝ)) volume := by
  let a : ℝ := 1 / (4 * (n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; positivity
  -- small interval (0, a)
  have hIoo : IntegrableOn (scaledHeat n) (Set.Ioo (0 : ℝ) a) volume := by
    have hcont : ContinuousOn (scaledHeat n) (Set.Ioo (0 : ℝ) a) :=
      (continuousOn_scaledHeat n hn).mono (by intro u hu; exact hu.1)
    have hmeas : AEStronglyMeasurable (scaledHeat n)
        (volume.restrict (Set.Ioo (0 : ℝ) a)) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    have hfin : volume (Set.Ioo (0 : ℝ) a) ≠ ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hconst : Integrable (fun _ : ℝ => (n : ℝ) ^ 3)
        (volume.restrict (Set.Ioo (0 : ℝ) a)) :=
      integrableOn_const (s := Set.Ioo (0 : ℝ) a) (C := (n : ℝ) ^ 3) hfin (by finiteness)
    refine Integrable.mono' hconst hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    apply ae_of_all
    intro u hu
    have hu0 : 0 < u := hu.1
    have ht0 : 0 ≤ ((n : ℝ) ^ 2) * u := by positivity
    have hK1 := heat1_abs_le_one (((n : ℝ) ^ 2) * u) ht0 (n : ℤ)
    have hK0 := heat1_abs_le_one (((n : ℝ) ^ 2) * u) ht0 (0 : ℤ)
    have hK02 : |heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)| ^ 2 ≤ 1 ^ 2 := by
      exact pow_le_pow_left₀ (abs_nonneg _) hK0 2
    rw [Real.norm_eq_abs]
    calc
      |scaledHeat n u| = (n : ℝ) ^ 3 *
          |heat1 (((n : ℝ) ^ 2) * u) (n : ℤ)| *
          |heat1 (((n : ℝ) ^ 2) * u) (0 : ℤ)| ^ 2 := by
        unfold scaledHeat
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
      _ ≤ (n : ℝ) ^ 3 * 1 * 1 ^ 2 := by
        gcongr
      _ = (n : ℝ) ^ 3 := by ring
  have hIoc : IntegrableOn (scaledHeat n) (Set.Ioc (0 : ℝ) a) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (f := scaledHeat n)).mpr hIoo
  -- large interval (a, ∞)
  have hIoi : IntegrableOn (scaledHeat n) (Set.Ioi a) volume := by
    have hbase : IntegrableOn heatTailMajorant (Set.Ioi a) volume :=
      integrableOn_heatTailMajorant.mono_set (by
        intro u hu
        have hua : a < u := Set.mem_Ioi.mp hu
        exact lt_trans ha hua)
    have hcont : ContinuousOn (scaledHeat n) (Set.Ioi a) :=
      (continuousOn_scaledHeat n hn).mono (by intro u hu; exact lt_trans ha (Set.mem_Ioi.mp hu))
    have hmeas : AEStronglyMeasurable (scaledHeat n)
        (volume.restrict (Set.Ioi a)) :=
      hcont.aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' hbase hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro u hu
    have hua : a < u := Set.mem_Ioi.mp hu
    have hu0 : 0 < u := lt_trans ha hua
    have h4n : 0 < 4 * (n : ℝ) := by positivity
    have h1 : 1 < u * (4 * (n : ℝ)) := by
      dsimp [a] at hua
      exact (div_lt_iff₀ h4n).mp hua
    have hge : 1 ≤ 4 * (n : ℝ) * u := by nlinarith
    rw [Real.norm_eq_abs]
    exact scaledHeat_eq_abs_bound_large hu0 hn hge
  have hunion : IntegrableOn (scaledHeat n) (Set.Ioc (0 : ℝ) a ∪ Set.Ioi a) volume :=
    hIoc.union hIoi
  have hset : Set.Ioc (0 : ℝ) a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro (h | h)
      · exact h.1
      · exact lt_trans ha (Set.mem_Ioi.mp h)
    · intro hu
      by_cases hua : u ≤ a
      · exact Or.inl ⟨hu, hua⟩
      · exact Or.inr (lt_of_not_ge hua)
  rwa [hset] at hunion

lemma integral_heatTailMajorant_Ioo_mono {a b : ℝ} (ha : 0 ≤ a) :
    (∫ u in Set.Ioo a b, heatTailMajorant u) ≤
      ∫ u in Set.Ioo (0 : ℝ) b, heatTailMajorant u := by
  apply MeasureTheory.setIntegral_mono_set
    (integrableOn_heatTailMajorant.mono_set (by intro u hu; exact hu.1))
  · change ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) b)), 0 ≤ heatTailMajorant u
    rw [ae_restrict_iff' measurableSet_Ioo]
    apply ae_of_all
    intro u hu
    unfold heatTailMajorant
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (Real.exp_pos _).le
  · rw [MeasureTheory.ae_le_set]
    have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) b := by
      intro u hu
      exact ⟨lt_of_le_of_lt ha hu.1, hu.2⟩
    rw [Set.sdiff_eq_empty.mpr hsub]
    simp



lemma integral_heatTailMajorant_Ioo_upper {a b : ℝ} (hab : a ≤ b) :
    (∫ u in Set.Ioo (0 : ℝ) a, heatTailMajorant u) ≤
      ∫ u in Set.Ioo (0 : ℝ) b, heatTailMajorant u := by
  apply MeasureTheory.setIntegral_mono_set
    (integrableOn_heatTailMajorant.mono_set (by intro u hu; exact hu.1))
  · change ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) b)), 0 ≤ heatTailMajorant u
    rw [ae_restrict_iff' measurableSet_Ioo]
    apply ae_of_all
    intro u hu
    unfold heatTailMajorant
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (Real.exp_pos _).le
  · rw [MeasureTheory.ae_le_set]
    have hsub : Set.Ioo (0 : ℝ) a ⊆ Set.Ioo (0 : ℝ) b := by
      intro u hu; exact ⟨hu.1, lt_of_lt_of_le hu.2 hab⟩
    rw [Set.sdiff_eq_empty.mpr hsub]
    simp

lemma tendsto_scaledHeat_integral_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioi δ, scaledHeat n u) atTop
      (𝓝 (∫ u in Set.Ioi δ, heatTailLimit u)) := by
  have hmeas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (scaledHeat n) (volume.restrict (Set.Ioi δ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hcont : ContinuousOn (scaledHeat n) (Set.Ioi δ) :=
      (continuousOn_scaledHeat n hn).mono (by
        intro u hu
        exact lt_trans hδ (Set.mem_Ioi.mp hu))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ u ∂(volume.restrict (Set.Ioi δ)), ‖scaledHeat n u‖ ≤ heatTailMajorant u := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      eventually_ge_atTop (Nat.ceil (1 / (4 * δ)))] with n hnpos hnδ
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro u hu
    have hua : δ < u := Set.mem_Ioi.mp hu
    have hu0 : 0 < u := lt_trans hδ hua
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have h4δ : 0 < 4 * δ := by positivity
    have hnδR : (Nat.ceil (1 / (4 * δ)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnδ
    have hle_real : 1 / (4 * δ) ≤ (n : ℝ) :=
      (Nat.le_ceil (1 / (4 * δ))).trans hnδR
    have h1 : 1 ≤ (n : ℝ) * (4 * δ) := by
      have := (div_le_iff₀ h4δ).mp hle_real
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hge : 1 ≤ 4 * (n : ℝ) * u := by nlinarith
    rw [Real.norm_eq_abs]
    exact scaledHeat_eq_abs_bound_large hu0 hnpos hge
  have hlim : ∀ᵐ u ∂(volume.restrict (Set.Ioi δ)),
      Tendsto (fun n : ℕ => scaledHeat n u) atTop (𝓝 (heatTailLimit u)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro u hu
    have hu0 : 0 < u := lt_trans hδ (Set.mem_Ioi.mp hu)
    exact tendsto_scaled_heat_tail u hu0
  have hbound_int : Integrable heatTailMajorant (volume.restrict (Set.Ioi δ)) :=
    integrableOn_heatTailMajorant.mono_set (by
      intro u hu
      exact lt_trans hδ (Set.mem_Ioi.mp hu))
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi δ)) (l := atTop)
    (F := fun n u => scaledHeat n u)
    (f := fun u => heatTailLimit u)
    (bound := fun u => heatTailMajorant u)
    hmeas hbound hbound_int hlim
  simpa using hconv

lemma volume_real_Ioo_zero_pos {a : ℝ} (ha : 0 < a) :
    volume.real (Set.Ioo (0 : ℝ) a) = a := by
  rw [Measure.real, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

lemma small_part_integral_bound {n : ℕ} (hn : 0 < n) :
    ‖∫ u in Set.Ioo (0 : ℝ) (1 / (4 * (n : ℝ))), scaledHeat n u‖ ≤
      (n : ℝ) ^ 2 / 4 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) := by
  let a : ℝ := 1 / (4 * (n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; positivity
  have hvol : volume (Set.Ioo (0 : ℝ) a) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hC := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := scaledHeat n) (s := Set.Ioo (0 : ℝ) a)
    (C := (n : ℝ) ^ 3 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ))) hvol ?_
  · have hreal := volume_real_Ioo_zero_pos ha
    calc
      ‖∫ u in Set.Ioo (0 : ℝ) a, scaledHeat n u‖ ≤
          ((n : ℝ) ^ 3 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ))) * volume.real (Set.Ioo (0 : ℝ) a) := hC
      _ = ((n : ℝ) ^ 3 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ))) * a := by rw [hreal]
      _ = (n : ℝ) ^ 2 / 4 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ)) := by
        dsimp [a]
        field_simp [hnR.ne']
  · intro u hu
    have hu0 : 0 < u := hu.1
    have hu_lt : u < 1 / (4 * (n : ℝ)) := hu.2
    rw [Real.norm_eq_abs]
    exact scaledHeat_eq_abs_bound_small hu0 hn hu_lt

lemma tendsto_small_part_integral_zero :
    Tendsto (fun n : ℕ =>
      ∫ u in Set.Ioo (0 : ℝ) (1 / (4 * (n : ℝ))), scaledHeat n u)
      atTop (𝓝 0) := by
  have hpoly : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s := (2 : ℝ))
      (b := (3 / 8 : ℝ)) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ)) *
        Real.exp (-(3 / 8 : ℝ) * (n : ℝ))) atTop (𝓝 0) := h
    simpa [Real.rpow_natCast] using h2
  have hbound : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 2 / 4 * Real.exp (-(3 / 8 : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
    have h := hpoly.const_mul (1 / 4 : ℝ)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Eventually.of_forall fun n => norm_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact small_part_integral_bound hn
  · exact hbound

lemma tendsto_majorant_Ioo_zero :
    Tendsto (fun k : ℕ =>
      ∫ u in Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)), heatTailMajorant u)
      atTop (𝓝 0) := by
  have hsm : ∀ k : ℕ, MeasurableSet (Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))) :=
    fun _ => measurableSet_Ioo
  have hanti : Antitone (fun k : ℕ => Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))) := by
    intro i j hij u hu
    refine ⟨hu.1, ?_⟩
    exact lt_of_lt_of_le hu.2 (one_div_le_one_div_of_le (by positivity) (by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith))
  have hfi : ∃ k : ℕ, IntegrableOn heatTailMajorant
      (Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))) volume := by
    refine ⟨0, integrableOn_heatTailMajorant.mono_set ?_⟩
    intro u hu
    exact hu.1
  have ht := tendsto_setIntegral_of_antitone hsm hanti hfi
  have hinter : (⋂ k : ℕ, Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))) = ∅ := by
    ext u
    constructor
    · intro hu
      have hu0 : 0 < u := (Set.mem_iInter.mp hu 0).1
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hu0
      have hmem := Set.mem_iInter.mp hu k
      linarith [hmem.2, hk]
    · intro hu
      simp at hu
  simp only [hinter, setIntegral_empty] at ht
  simpa [one_div] using ht

lemma integral_Ioi_zero_split {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi (0 : ℝ)))
    {a δ : ℝ} (ha : 0 < a) (haδ : a < δ) :
    (∫ u in Set.Ioi (0 : ℝ), f u) =
      (∫ u in Set.Ioc (0 : ℝ) a, f u) +
      (∫ u in Set.Ioc a δ, f u) + (∫ u in Set.Ioi δ, f u) := by
  have hset : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) a ∪ (Set.Ioc a δ ∪ Set.Ioi δ) := by
    ext u
    constructor
    · intro hu
      by_cases h1 : u ≤ a
      · exact Or.inl ⟨hu, h1⟩
      · have h2 : a < u := lt_of_not_ge h1
        by_cases h3 : u ≤ δ
        · exact Or.inr (Or.inl ⟨h2, h3⟩)
        · exact Or.inr (Or.inr (lt_of_not_ge h3))
    · rintro (h | h | h)
      · exact h.1
      · exact lt_trans ha h.1
      · exact lt_trans (lt_trans ha haδ) h
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a δ ∪ Set.Ioi δ) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    rcases h2 with h2 | h2
    · linarith [show u ≤ a from h1.2, show a < u from h2.1]
    · linarith [show u ≤ a from h1.2, haδ, show δ < u from Set.mem_Ioi.mp h2]
  have hdisj2 : Disjoint (Set.Ioc a δ) (Set.Ioi δ) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    exact not_lt_of_ge h1.2 h2
  have hint1 : IntegrableOn f (Set.Ioc (0 : ℝ) a) volume :=
    hf.mono_set (by intro u hu; exact hu.1)
  have hint23 : IntegrableOn f (Set.Ioc a δ ∪ Set.Ioi δ) volume := by
    refine IntegrableOn.union ?_ ?_
    · exact hf.mono_set (by intro u hu; exact lt_trans ha hu.1)
    · exact hf.mono_set (by intro u hu; exact lt_trans (lt_trans ha haδ) hu)
  have hint2 : IntegrableOn f (Set.Ioc a δ) volume :=
    hf.mono_set (by intro u hu; exact lt_trans ha hu.1)
  have hint3 : IntegrableOn f (Set.Ioi δ) volume :=
    hf.mono_set (by intro u hu; exact lt_trans (lt_trans ha haδ) hu)
  rw [hset, setIntegral_union hdisj1 (measurableSet_Ioc.union measurableSet_Ioi) hint1 hint23,
    setIntegral_union hdisj2 measurableSet_Ioi hint2 hint3, add_assoc]

lemma abs_integral_heatTailLimit_Ioo_le {δ : ℝ} (_hδ : 0 < δ) :
    |∫ u in Set.Ioo (0 : ℝ) δ, heatTailLimit u| ≤
      ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
  have hL : IntegrableOn heatTailLimit (Set.Ioo (0 : ℝ) δ) volume :=
    integrableOn_heatTailLimit.mono_set (by intro u hu; exact hu.1)
  have hg : IntegrableOn heatTailMajorant (Set.Ioo (0 : ℝ) δ) volume :=
    integrableOn_heatTailMajorant.mono_set (by intro u hu; exact hu.1)
  have hmeas : AEStronglyMeasurable heatTailLimit
      (volume.restrict (Set.Ioo (0 : ℝ) δ)) := hL.aestronglyMeasurable
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) δ)),
      ‖heatTailLimit u‖ ≤ heatTailMajorant u := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    apply ae_of_all
    intro u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs]
    exact heatTailLimit_abs_le_majorant hu0
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le hg hbound
  simpa [Real.norm_eq_abs] using hnorm

lemma scaledHeat_zero (u : ℝ) : scaledHeat 0 u = 0 := by
  unfold scaledHeat
  norm_num

lemma norm_integral_Ioc_scaledHeat_le_majorant {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (_hδ : 0 < δ) (_haδ : 1 / (4 * (n : ℝ)) < δ) :
    ‖∫ u in Set.Ioc (1 / (4 * (n : ℝ))) δ, scaledHeat n u‖ ≤
      ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < 1 / (4 * (n : ℝ)) := by positivity
  have hg : IntegrableOn heatTailMajorant (Set.Ioc (1 / (4 * (n : ℝ))) δ) volume :=
    integrableOn_heatTailMajorant.mono_set (by
      intro u hu
      exact lt_trans ha hu.1)
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioc (1 / (4 * (n : ℝ))) δ)),
      ‖scaledHeat n u‖ ≤ heatTailMajorant u := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    apply ae_of_all
    intro u hu
    have hua : 1 / (4 * (n : ℝ)) < u := hu.1
    have hu0 : 0 < u := lt_trans ha hua
    have h4n : 0 < 4 * (n : ℝ) := by positivity
    have h1 : 1 < u * (4 * (n : ℝ)) := (div_lt_iff₀ h4n).mp hua
    have hge : 1 ≤ 4 * (n : ℝ) * u := by nlinarith
    rw [Real.norm_eq_abs]
    exact scaledHeat_eq_abs_bound_large hu0 hn hge
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le hg hbound
  have hnorm' : ‖∫ u in Set.Ioc (1 / (4 * (n : ℝ))) δ, scaledHeat n u‖ ≤
      ∫ u in Set.Ioc (1 / (4 * (n : ℝ))) δ, heatTailMajorant u := by
    simpa using hnorm
  have hIoo : (∫ u in Set.Ioc (1 / (4 * (n : ℝ))) δ, heatTailMajorant u) =
      ∫ u in Set.Ioo (1 / (4 * (n : ℝ))) δ, heatTailMajorant u :=
    MeasureTheory.integral_Ioc_eq_integral_Ioo
  rw [hIoo] at hnorm'
  have hle := MeasureTheory.setIntegral_mono_set
    (f := heatTailMajorant) (s := Set.Ioo (1 / (4 * (n : ℝ))) δ)
    (t := Set.Ioo (0 : ℝ) δ)
    (integrableOn_heatTailMajorant.mono_set (by intro u hu; exact hu.1))
    (by
      change ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) δ)), 0 ≤ heatTailMajorant u
      rw [ae_restrict_iff' measurableSet_Ioo]
      apply ae_of_all
      intro u hu
      unfold heatTailMajorant
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _)
        (Real.exp_pos _).le)
    (by
      rw [MeasureTheory.ae_le_set]
      have hsub : Set.Ioo (1 / (4 * (n : ℝ))) δ ⊆ Set.Ioo (0 : ℝ) δ := by
        intro u hu
        exact ⟨lt_trans ha hu.1, hu.2⟩
      rw [Set.sdiff_eq_empty.mpr hsub]
      simp)
  exact hnorm'.trans hle

lemma abs_integral_heatTailLimit_Ioo_subset_le {a δ : ℝ} (ha : 0 < a) (_haδ : a < δ) :
    |∫ u in Set.Ioo a δ, heatTailLimit u| ≤
      ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
  have hL : IntegrableOn heatTailLimit (Set.Ioo a δ) volume :=
    integrableOn_heatTailLimit.mono_set (by intro u hu; exact lt_trans ha hu.1)
  have hg : IntegrableOn heatTailMajorant (Set.Ioo a δ) volume :=
    integrableOn_heatTailMajorant.mono_set (by intro u hu; exact lt_trans ha hu.1)
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioo a δ)),
      ‖heatTailLimit u‖ ≤ heatTailMajorant u := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    apply ae_of_all
    intro u hu
    have hu0 : 0 < u := lt_trans ha hu.1
    rw [Real.norm_eq_abs]
    exact heatTailLimit_abs_le_majorant hu0
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le hg hbound
  have hnorm' : |∫ u in Set.Ioo a δ, heatTailLimit u| ≤
      ∫ u in Set.Ioo a δ, heatTailMajorant u := by
    simpa [Real.norm_eq_abs] using hnorm
  have hmono : (∫ u in Set.Ioo a δ, heatTailMajorant u) ≤
      ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
    apply MeasureTheory.setIntegral_mono_set
      (integrableOn_heatTailMajorant.mono_set (by intro u hu; exact hu.1))
    · change ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) δ)), 0 ≤ heatTailMajorant u
      rw [ae_restrict_iff' measurableSet_Ioo]
      apply ae_of_all
      intro u hu
      unfold heatTailMajorant
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (Real.exp_pos _).le
    · rw [MeasureTheory.ae_le_set]
      have hsub : Set.Ioo a δ ⊆ Set.Ioo (0 : ℝ) δ := by
        intro u hu; exact ⟨lt_trans ha hu.1, hu.2⟩
      rw [Set.sdiff_eq_empty.mpr hsub]
      simp
  exact hnorm'.trans hmono

lemma tendsto_scaledHeat_integral :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), scaledHeat n u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), heatTailLimit u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hKseq := tendsto_majorant_Ioo_zero
  rw [Metric.tendsto_atTop] at hKseq
  obtain ⟨K, hK⟩ := hKseq (ε / 8) (by positivity)
  let δ : ℝ := 1 / ((K : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hG_nonneg : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioo
    intro u hu
    unfold heatTailMajorant
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (Real.exp_pos _).le
  have hG_lt : (∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u) < ε / 8 := by
    have hdist := hK K le_rfl
    have hdist' : |(∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u) - 0| < ε / 8 := by
      simpa [Real.dist_eq, δ] using hdist
    simpa [abs_of_nonneg hG_nonneg] using hdist'
  have htail_conv := tendsto_scaledHeat_integral_tail hδ
  rw [Metric.tendsto_atTop] at htail_conv
  obtain ⟨Ntail, hNtail⟩ := htail_conv (ε / 4) (by positivity)
  have hsmall_conv := tendsto_small_part_integral_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at hsmall_conv
  rw [Metric.tendsto_atTop] at hsmall_conv
  obtain ⟨Nsmall, hNsmall⟩ := hsmall_conv (ε / 8) (by positivity)
  refine ⟨max (max Ntail Nsmall) (K + 2), ?_⟩
  intro n hnN
  have hn_tail : Ntail ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have hn_small : Nsmall ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  have hn_K : K + 2 ≤ n := le_trans (le_max_right _ _) hnN
  have hnpos : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let a : ℝ := 1 / (4 * (n : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a < δ := by
    dsimp [a, δ]
    apply (one_div_lt_one_div (by positivity : 0 < 4 * (n : ℝ))
      (by positivity : 0 < (K : ℝ) + 1)).mpr
    have hK2 : (K : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn_K
    linarith
  have htail_abs : |(∫ u in Set.Ioi δ, scaledHeat n u) -
      (∫ u in Set.Ioi δ, heatTailLimit u)| < ε / 4 := by
    have h := hNtail n hn_tail
    simpa [Real.dist_eq] using h
  have hsmall_val : ‖∫ u in Set.Ioo (0 : ℝ) a, scaledHeat n u‖ < ε / 8 := by
    have h := hNsmall n hn_small
    simpa [a, Real.dist_eq, abs_of_nonneg (norm_nonneg _), one_div] using h
  have hIoc_small : ‖∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u‖ < ε / 8 := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact hsmall_val
  have hmid : ‖∫ u in Set.Ioc a δ, scaledHeat n u‖ ≤
      ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
    have h := norm_integral_Ioc_scaledHeat_le_majorant hnpos hδ haδ
    simpa [a] using h
  have hLsmall : ‖∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u‖ ≤
      ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, Real.norm_eq_abs]
    exact (abs_integral_heatTailLimit_Ioo_le ha).trans
      (integral_heatTailMajorant_Ioo_upper haδ.le)
  have hLmid : ‖∫ u in Set.Ioc a δ, heatTailLimit u‖ ≤
      ∫ u in Set.Ioo (0 : ℝ) δ, heatTailMajorant u := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, Real.norm_eq_abs]
    exact abs_integral_heatTailLimit_Ioo_subset_le ha haδ
  have hsplitF := integral_Ioi_zero_split (integrableOn_scaledHeat n hnpos) ha haδ
  have hsplitL := integral_Ioi_zero_split integrableOn_heatTailLimit ha haδ
  have hdiff_eq : (∫ u in Set.Ioi (0 : ℝ), scaledHeat n u) -
      (∫ u in Set.Ioi (0 : ℝ), heatTailLimit u) =
      ((∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u) -
        (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u)) +
      ((∫ u in Set.Ioc a δ, scaledHeat n u) -
        (∫ u in Set.Ioc a δ, heatTailLimit u)) +
      ((∫ u in Set.Ioi δ, scaledHeat n u) -
        (∫ u in Set.Ioi δ, heatTailLimit u)) := by
    rw [hsplitF, hsplitL]
    ring
  rw [Real.dist_eq]
  change |(∫ u in Set.Ioi (0 : ℝ), scaledHeat n u) -
      (∫ u in Set.Ioi (0 : ℝ), heatTailLimit u)| < ε
  rw [hdiff_eq]
  have h1 : ‖(∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u) -
      (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u)‖ < ε / 4 := by
    have htri := norm_sub_le
      (∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u)
      (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u)
    have hsum : ‖∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u‖ +
        ‖∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u‖ < ε / 4 := by
      linarith [hG_lt]
    exact lt_of_le_of_lt htri hsum
  have h2 : ‖(∫ u in Set.Ioc a δ, scaledHeat n u) -
      (∫ u in Set.Ioc a δ, heatTailLimit u)‖ < ε / 4 := by
    have htri := norm_sub_le
      (∫ u in Set.Ioc a δ, scaledHeat n u)
      (∫ u in Set.Ioc a δ, heatTailLimit u)
    have hsum : ‖∫ u in Set.Ioc a δ, scaledHeat n u‖ +
        ‖∫ u in Set.Ioc a δ, heatTailLimit u‖ < ε / 4 := by
      linarith [hG_lt]
    exact lt_of_le_of_lt htri hsum
  have h3 : ‖(∫ u in Set.Ioi δ, scaledHeat n u) -
      (∫ u in Set.Ioi δ, heatTailLimit u)‖ < ε / 4 := by
    simpa [Real.norm_eq_abs] using htail_abs
  have htri1 := norm_add_le
    (((∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u) -
        (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u)) +
      ((∫ u in Set.Ioc a δ, scaledHeat n u) -
        (∫ u in Set.Ioc a δ, heatTailLimit u)))
    ((∫ u in Set.Ioi δ, scaledHeat n u) -
      (∫ u in Set.Ioi δ, heatTailLimit u))
  have htri2 := norm_add_le
    ((∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u) -
      (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u))
    ((∫ u in Set.Ioc a δ, scaledHeat n u) -
      (∫ u in Set.Ioc a δ, heatTailLimit u))
  have hnormlt : ‖((∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u) -
        (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u)) +
      ((∫ u in Set.Ioc a δ, scaledHeat n u) -
        (∫ u in Set.Ioc a δ, heatTailLimit u)) +
      ((∫ u in Set.Ioi δ, scaledHeat n u) -
        (∫ u in Set.Ioi δ, heatTailLimit u))‖ < ε := by
    calc
      _ ≤ ‖((∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u) -
            (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u)) +
          ((∫ u in Set.Ioc a δ, scaledHeat n u) -
            (∫ u in Set.Ioc a δ, heatTailLimit u))‖ +
          ‖(∫ u in Set.Ioi δ, scaledHeat n u) -
            (∫ u in Set.Ioi δ, heatTailLimit u)‖ := htri1
      _ ≤ ‖(∫ u in Set.Ioc (0 : ℝ) a, scaledHeat n u) -
            (∫ u in Set.Ioc (0 : ℝ) a, heatTailLimit u)‖ +
          ‖(∫ u in Set.Ioc a δ, scaledHeat n u) -
            (∫ u in Set.Ioc a δ, heatTailLimit u)‖ +
          ‖(∫ u in Set.Ioi δ, scaledHeat n u) -
            (∫ u in Set.Ioi δ, heatTailLimit u)‖ := by
        linarith [htri2]
      _ < ε / 4 + ε / 4 + ε / 4 := by linarith
      _ = 3 * ε / 4 := by ring
      _ < ε := by linarith
  simpa [Real.norm_eq_abs] using hnormlt


def heat3 (t : ℝ) (x : Fin 3 → ℤ) : ℝ :=
  ∏ i : Fin 3, heat1 t (x i)

def cubicGreen (x : Fin 3 → ℤ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), heat3 t x

def axisPoint (n : ℕ) : Fin 3 → ℤ :=
  fun i => if i = 0 then (n : ℤ) else 0

def axisGreen (n : ℕ) : ℝ := cubicGreen (axisPoint n)

lemma heat3_axisPoint (t : ℝ) (n : ℕ) :
    heat3 t (axisPoint n) = heat1 t (n : ℤ) * (heat1 t (0 : ℤ)) ^ 2 := by
  unfold heat3 axisPoint
  rw [Fin.prod_univ_three]
  simp [pow_two]
  ring

lemma axisGreen_eq_integral (n : ℕ) :
    axisGreen n =
      ∫ t in Set.Ioi (0 : ℝ), heat1 t (n : ℤ) * (heat1 t (0 : ℤ)) ^ 2 := by
  unfold axisGreen cubicGreen
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  exact heat3_axisPoint t n

lemma axisGreen_scaled (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * axisGreen n =
      ∫ u in Set.Ioi (0 : ℝ), scaledHeat n u := by
  rw [axisGreen_eq_integral]
  let g : ℝ → ℝ := fun t => heat1 t (n : ℤ) * (heat1 t (0 : ℤ)) ^ 2
  have hscale : ((n : ℝ) ^ 2) * (∫ u in Set.Ioi (0 : ℝ), g (((n : ℝ) ^ 2) * u)) =
      ∫ t in Set.Ioi (0 : ℝ), g t := by
    have h := integral_comp_mul_left_Ioi' (g := g) (a := 0)
      (b := (n : ℝ) ^ 2) (by positivity : 0 < (n : ℝ) ^ 2)
    simpa [smul_eq_mul, g] using h
  have h1 : (n : ℝ) * (∫ t in Set.Ioi (0 : ℝ), g t) =
      (n : ℝ) ^ 3 * ∫ u in Set.Ioi (0 : ℝ), g (((n : ℝ) ^ 2) * u) := by
    rw [← hscale]
    ring
  have h2 : (n : ℝ) ^ 3 * (∫ u in Set.Ioi (0 : ℝ), g (((n : ℝ) ^ 2) * u)) =
      ∫ u in Set.Ioi (0 : ℝ), (n : ℝ) ^ 3 * g (((n : ℝ) ^ 2) * u) := by
    rw [integral_const_mul]
  have h3 : (∫ u in Set.Ioi (0 : ℝ), (n : ℝ) ^ 3 * g (((n : ℝ) ^ 2) * u)) =
      ∫ u in Set.Ioi (0 : ℝ), scaledHeat n u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    unfold scaledHeat g
    ring
  exact h1.trans (h2.trans h3)

/-- The infinite cubic unnormalized-Laplacian Green function at axis separation `n`
has the continuum tail `n * axisGreen n → 1/(4π)`. -/
theorem axis_green_tail :
    Tendsto (fun n : ℕ => (n : ℝ) * axisGreen n) atTop (𝓝 (1 / (4 * Real.pi))) := by
  have hscaled := tendsto_scaledHeat_integral
  have hlim : Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), scaledHeat n u) atTop
      (𝓝 (1 / (4 * Real.pi))) := by
    simpa [integral_heatTailLimit] using hscaled
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (axisGreen_scaled n hn).symm

end E8Action.CoulombKernel
