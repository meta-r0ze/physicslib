import E8Transitions.Growth

/-!
# How a small difference grows

A round patch with a little more in it grows by the same rule as the rest: `x'' = Λx/3 - N/(6x²)`, with the
same count `N` and the same `Λ`. Units `8πG = 1`.

* `pull`: this is the expansion law of `Growth`, read as an acceleration.
* `difference_growth`: a patch behind by a small `y = -aδ/3` is denser by the fraction `δ`, and
  `δ'' + 2Hδ' = (ρ/2) δ`.
* `grows_with_size`: while matter alone fills the budget, `δ` grows in step with `a`.
* `frozen`: once the constant part is alone, `a²δ'` is fixed, so `δ` stops growing.

What sets `δ` at the start is not derived. `Alike.alike_stays` shows it cannot arise in an exact update.
-/

noncomputable section
namespace E8Transitions.Differences

/-- Acceleration of a round patch of size `x` that holds the count `N`. -/
def patch (Λ N x : ℝ) : ℝ := Λ * x / 3 - N / (6 * x ^ 2)

/-- The expansion law and the change of the rate give the patch rule: `a'' = a (H² + H')`. -/
theorem pull {a H N Λ : ℝ} (ha : a ≠ 0) (h : 3 * H ^ 2 = N / a ^ 3 + Λ) :
    a * (H ^ 2 + -(N / a ^ 3) / 2) = patch Λ N a := by
  have : H ^ 2 = (N / a ^ 3 + Λ) / 3 := by linarith
  rw [this, patch]; field_simp; ring

/-- A patch that is behind by a small `y` is pulled by `(Λ/3 + ρ/3) y`. -/
theorem patch_slope {Λ N x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (patch Λ N) (Λ / 3 + N / x ^ 3 / 3) x := by
  have h1 := ((hasDerivAt_id' x).const_mul Λ).div_const 3
  have h2 := (hasDerivAt_const x N).fun_div (((hasDerivAt_id' x).fun_pow 2).const_mul 6)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))
  refine (h1.fun_sub h2).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- **The growth of a difference.** Put `y = -aδ/3`. Then `y'' = (Λ/3 + ρ/3) y` is
`δ'' + 2Hδ' = (ρ/2) δ`. -/
theorem difference_growth {a a₁ δ δ₁ : ℝ → ℝ} {δ₂ N Λ t : ℝ} (h0 : a t ≠ 0)
    (ha : ∀ s, HasDerivAt a (a₁ s) s) (ha₁ : HasDerivAt a₁ (patch Λ N (a t)) t)
    (hδ : ∀ s, HasDerivAt δ (δ₁ s) s) (hδ₁ : HasDerivAt δ₁ δ₂ t) :
    HasDerivAt (fun s => -(a₁ s * δ s + a s * δ₁ s) / 3)
      ((Λ / 3 + N / a t ^ 3 / 3) * (-(a t * δ t) / 3)) t ↔
      δ₂ + 2 * (a₁ t / a t) * δ₁ t = N / a t ^ 3 / 2 * δ t := by
  have h : HasDerivAt (fun s => -(a₁ s * δ s + a s * δ₁ s) / 3)
      (-(patch Λ N (a t) * δ t + a₁ t * δ₁ t + (a₁ t * δ₁ t + a t * δ₂)) / 3) t :=
    ((((ha₁.fun_mul (hδ t)).fun_add ((ha t).fun_mul hδ₁)).fun_neg).div_const 3)
  have e : -(patch Λ N (a t) * δ t + a₁ t * δ₁ t + (a₁ t * δ₁ t + a t * δ₂)) / 3 -
      (Λ / 3 + N / a t ^ 3 / 3) * (-(a t * δ t) / 3) =
      -(a t / 3) * (δ₂ + 2 * (a₁ t / a t) * δ₁ t - N / a t ^ 3 / 2 * δ t) := by
    unfold patch; field_simp; ring
  constructor
  · intro H
    have := h.unique H
    rw [this, sub_self] at e
    have := (mul_eq_zero.mp e.symm).resolve_left (by simpa using h0)
    linarith
  · intro H
    refine h.congr_deriv ?_
    rw [H, sub_self, mul_zero] at e
    linarith

/-- The velocity of `y = -aδ/3` used above. -/
theorem lag_velocity {a a₁ δ δ₁ : ℝ → ℝ} {t : ℝ} (ha : HasDerivAt a (a₁ t) t)
    (hδ : HasDerivAt δ (δ₁ t) t) :
    HasDerivAt (fun s => -(a s * δ s) / 3) (-(a₁ t * δ t + a t * δ₁ t) / 3) t :=
  ((ha.fun_mul hδ).fun_neg).div_const 3

/-- **While matter fills the budget a difference grows in step with size**: `δ = a` solves the law. -/
theorem grows_with_size {a H N : ℝ} (ha : a ≠ 0) (h : 3 * H ^ 2 = N / a ^ 3 + 0) :
    patch 0 N a + 2 * H * (a * H) = N / a ^ 3 / 2 * a := by
  rw [← pull ha h]
  linear_combination a * h

/-- **With only the constant part left, a difference stops**: `a² δ'` is fixed. -/
theorem frozen {a δ₁ : ℝ → ℝ} {a₁ δ₂ t : ℝ} (ha : HasDerivAt a a₁ t)
    (hδ : HasDerivAt δ₁ δ₂ t) (h : δ₂ + 2 * (a₁ / a t) * δ₁ t = 0) :
    HasDerivAt (fun s => a s ^ 2 * δ₁ s) 0 t := by
  refine ((ha.fun_pow 2).fun_mul hδ).congr_deriv ?_
  have : δ₂ = -(2 * (a₁ / a t) * δ₁ t) := by linarith
  rw [this]; push_cast; field_simp; ring

end E8Transitions.Differences
