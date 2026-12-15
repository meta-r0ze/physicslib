import ParticleTransfer.CKM

/-! Forward-compatible placements of the jump and the scope of removal. -/
noncomputable section
namespace ParticleTransfer.QuarkPaths
open CKM Matrix ComplexConjugate

/-- Extreme placements filter the jump once. The middle placement leaves it bare. -/
theorem jump_paths (A a B b H j : ℝ) (u : ℂ) :
    let C := rot12 A a
    let P := rot23 B b
    let W := rot13 H j u
    (P*C*W) 0 2 = A * (j * conj u) ∧
    (P*W*C) 0 2 = j * conj u ∧
    (W*P*C) 0 2 = B * (j * conj u) ∧
    (P*C*W) 2 0 = H*a*b - B*j*u ∧
    (P*W*C) 2 0 = (a:ℂ)*b - A*B*j*u ∧
    (W*P*C) 2 0 = H*a*b - A*j*u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rot12, rot23, rot13, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For nonzero jump the two filters are observable even in modulus. -/
theorem filtered (z : ℂ) (hz : z ≠ 0) (c : ℝ) (hc : 0 < c) (h : c < 1) :
    ‖(c:ℂ)*z‖ < ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) h

/-- Signed difference between coherent weight and a subset subtraction
on these very paths. t is the two-step, d the returned jump magnitude. -/
theorem residual (t d : ℝ) (u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq ((t:ℂ) - d*u) - (t^2-d^2) = 2*d*(d-t*u.re) := by
  simp [Complex.normSq_apply] at hu ⊢
  linear_combination d^2 * hu

/-- A filtered jump and an undiminished or larger two-step oversubtract
in the coherent sum if the bare corner phase is retained. -/
theorem strict_residual (t d : ℝ) (u : ℂ) (hu : Complex.normSq u = 1)
    (hx : u.re = cornerRatio) (hd : 0 < d) (hf : d < s13)
    (ht : s12 * vcb ≤ t) :
    Complex.normSq ((t:ℂ) - d*u) < t^2-d^2 := by
  apply sub_neg.mp
  rw [residual t d u hu, hx]
  have hp : 0 < s12 * vcb := mul_pos (by linarith [s12_bounds.1]) (by linarith [vcb_bounds.1])
  have he : s12 * vcb * cornerRatio = s13 := by
    unfold cornerRatio
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  have hl := mul_le_mul_of_nonneg_right ht (show 0 ≤ cornerRatio by linarith [cornerRatio_bounds.1])
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

end ParticleTransfer.QuarkPaths
