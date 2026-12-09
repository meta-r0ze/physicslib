import Mathlib.Analysis.SumIntegralComparisons

/-!
# A certified-quadrature kit (bridge task B6a)

The decay's remaining numbers (the electron-loop envelope `Gamma1`, the W remainder, the tau
thresholds) are one-dimensional integrals. For a monotone piece, left and right sums on a uniform
grid bracket the integral; this module states that bracket at any step `h`, from Mathlib's unit-step
comparisons (`AntitoneOn.integral_le_sum`, `AntitoneOn.sum_le_integral`).

* `antitone_bracket`: for `f` antitone on `[a, a + hN]`,
  `h Σ_{i<N} f(a + h(i+1)) ≤ ∫_a^{a+hN} f ≤ h Σ_{i<N} f(a + hi)`.
* `monotone_bracket`: the same with the two sums exchanged.

The bracket's width is `h (f(a) − f(a + hN))`, so `N` steps give the integral to that accuracy with
no error constant to estimate. Piecewise monotone integrands are bracketed piece by piece.
-/

noncomputable section
namespace PMElementaryParticlesDecay.Quadrature
open Set

/-- **The bracket for an antitone piece.** -/
theorem antitone_bracket {f : ℝ → ℝ} {a h : ℝ} (hh : 0 < h) (N : ℕ)
    (hf : AntitoneOn f (Icc a (a + h * N))) :
    h * ∑ i ∈ Finset.range N, f (a + h * ((i : ℝ) + 1)) ≤ ∫ x in a..a + h * N, f x ∧
      ∫ x in a..a + h * N, f x ≤ h * ∑ i ∈ Finset.range N, f (a + h * (i : ℝ)) := by
  set g : ℝ → ℝ := fun t => f (h * t + a) with hgdef
  have hg : AntitoneOn g (Icc 0 (0 + (N : ℝ))) := by
    intro x hx y hy hxy
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [zero_add, mem_Icc] at hx hy
    have hx' : h * x + a ∈ Icc a (a + h * N) :=
      ⟨by nlinarith [mul_nonneg hh.le hx.1], by nlinarith [mul_le_mul_of_nonneg_left hx.2 hh.le]⟩
    have hy' : h * y + a ∈ Icc a (a + h * N) :=
      ⟨by nlinarith [mul_nonneg hh.le hy.1], by nlinarith [mul_le_mul_of_nonneg_left hy.2 hh.le]⟩
    exact hf hx' hy' (by nlinarith [mul_le_mul_of_nonneg_left hxy hh.le])
  have hint : ∫ t in (0 : ℝ)..0 + (N : ℝ), g t = h⁻¹ * ∫ x in a..a + h * N, f x := by
    rw [zero_add, hgdef, intervalIntegral.integral_comp_mul_add (f := f) hh.ne' a, smul_eq_mul,
      mul_zero, zero_add, add_comm (h * (N : ℝ)) a]
  have h1 := hg.integral_le_sum
  have h2 := hg.sum_le_integral
  rw [hint] at h1 h2
  have e1 : ∑ i ∈ Finset.range N, g (0 + ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range N, f (a + h * ((i : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hgdef]
    congr 1
    push_cast
    ring
  have e0 : ∑ i ∈ Finset.range N, g (0 + (i : ℝ)) =
      ∑ i ∈ Finset.range N, f (a + h * (i : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hgdef]
    congr 1
    ring
  rw [e1] at h2
  rw [e0] at h1
  constructor
  · have := mul_le_mul_of_nonneg_left h2 hh.le
    rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
  · have := mul_le_mul_of_nonneg_left h1 hh.le
    rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this

/-- **The bracket for a monotone piece.** -/
theorem monotone_bracket {f : ℝ → ℝ} {a h : ℝ} (hh : 0 < h) (N : ℕ)
    (hf : MonotoneOn f (Icc a (a + h * N))) :
    h * ∑ i ∈ Finset.range N, f (a + h * (i : ℝ)) ≤ ∫ x in a..a + h * N, f x ∧
      ∫ x in a..a + h * N, f x ≤ h * ∑ i ∈ Finset.range N, f (a + h * ((i : ℝ) + 1)) := by
  have hb := antitone_bracket (f := fun x => -f x) hh N hf.neg
  simp only [Finset.sum_neg_distrib, intervalIntegral.integral_neg, mul_neg, neg_le_neg_iff] at hb
  exact ⟨hb.2, hb.1⟩

end PMElementaryParticlesDecay.Quadrature
