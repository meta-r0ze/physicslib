import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Retained algebra for the quarter-turn trial

plane_lift_sq and two_plane_lift_sq distinguish a one-plane Clifford lift
from a two-plane lift. quadrature_pythagoras and noninterference_iff characterize
amplitude quadrature. The weak refresh's two-plane sign exchange does not
supply a relative quarter turn for the same carrier class. These lemmas do
not select a CKM phase. Hermitian frame construction permits arbitrary
mixing phases (MassMixing.arbitrary_mixing). The physical current, its flux
and the sector basis remain open. Numerical comparisons belong to e8p.
-/

namespace PMFlavor.CPQuarterTurn

/-- Two anticommuting unit generators of a Euclidean Clifford algebra: their product squares to
`−1`. A half-turn in their plane lifts to this element, a quarter turn on spinors. -/
theorem plane_lift_sq {R : Type*} [Ring R] (a b : R) (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = -(b * a)) : (a * b) * (a * b) = -1 := by
  calc (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
    _ = a * (-(a * b)) * b := by rw [show b * a = -(a * b) by rw [hab, neg_neg]]
    _ = -((a * a) * (b * b)) := by noncomm_ring
    _ = -1 := by rw [ha, hb, one_mul]

/-- **Quadrature gives the right angle.** If `a + b + c = 0` and `c = i t a` with `t` real, then
`|b|² = |a|² + |c|²`. -/
theorem quadrature_pythagoras (a b c : ℂ) (t : ℝ) (hsum : a + b + c = 0)
    (hc : c = Complex.I * t * a) :
    Complex.normSq b = Complex.normSq a + Complex.normSq c := by
  have hb : b = -a - c := by linear_combination hsum
  subst hb; subst hc
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im]
  ring

/-- **The sign exchange lifts to `±1` on spinors.** `v ↦ −v` is a half-turn in two orthogonal
planes; its lift `(e_a e_b)(e_c e_d)` (the two plane lifts commute) squares to `+1`, so its
eigenvalues are `±1`: no quarter turn. -/
theorem two_plane_lift_sq {R : Type*} [Ring R] (p q : R) (hp : p * p = -1) (hq : q * q = -1)
    (hpq : p * q = q * p) : (p * q) * (p * q) = 1 := by
  calc (p * q) * (p * q) = p * (q * p) * q := by noncomm_ring
    _ = p * (p * q) * q := by rw [hpq]
    _ = (p * p) * (q * q) := by noncomm_ring
    _ = 1 := by rw [hp, hq, neg_mul_neg, one_mul]

/-- **Quadrature is non-interference.** Two route amplitudes add their probabilities exactly when
their interference term vanishes, `Re(a c̄) = 0`: the right angle at `α` says the `u`- and
`t`-mediated `d → b` routes do not interfere. -/
theorem noninterference_iff (a c : ℂ) :
    Complex.normSq (a + c) = Complex.normSq a + Complex.normSq c ↔
      (a * (starRingEnd ℂ) c).re = 0 := by
  rw [Complex.normSq_add]
  constructor <;> intro h <;> linarith

end PMFlavor.CPQuarterTurn
