import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Finite Hermitian resolvent identity

Fix a finite basis, a Hermitian generator and a state. Finite spatial
volume alone does not ensure a finite basis for every field.

* `resolvent`: `G(z) = (z − H)⁻¹`.
* `resolvent_conjTranspose`: `G(z)ᴴ = G(z̄)`.
* `resolvent_sub_adjoint`: `G − Gᴴ = (z̄ − z) G Gᴴ` (the resolvent identity at `z` and `z̄`).
* `optical`: for any state `v`, `⟨v, G v⟩ − ⟨v, Gᴴ v⟩ = (z̄ − z) Σ_f |(Gᴴ v)_f|²`.
* `optical_im`: at `z = E + iε`, `⟨v, G v⟩ − ⟨v, Gᴴ v⟩ = −2iε Σ_f |(Gᴴ v)_f|²`.

**Decay interpretation.** One must supply the dressed generator, the
weak insertion, and a decomposition into physical final channels. At
nonzero smearing this is a norm identity. The real and virtual split,
zero-mode prescription and inclusive rate limit are not settled here. The finite
identity alone gives no uniform bound as the smearing goes to zero.
-/

noncomputable section
namespace E8Action.InclusiveRate
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvent `G(z) = (z − H)⁻¹`. -/
def resolvent (H : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ := (z • (1 : Matrix n n ℂ) - H)⁻¹

/-- `G(z)ᴴ = G(z̄)` for Hermitian `H`. -/
theorem resolvent_conjTranspose (H : Matrix n n ℂ) (hH : H.IsHermitian) (z : ℂ) :
    (resolvent H z)ᴴ = resolvent H (star z) := by
  unfold resolvent
  rw [conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.eq]

/-- **The resolvent identity at `z` and `z̄`.** `G − Gᴴ = (z̄ − z) G Gᴴ`. -/
theorem resolvent_sub_adjoint (H : Matrix n n ℂ) (hH : H.IsHermitian) (z : ℂ)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - H).det)
    (hB : IsUnit (star z • (1 : Matrix n n ℂ) - H).det) :
    resolvent H z - (resolvent H z)ᴴ =
      (star z - z) • (resolvent H z * (resolvent H z)ᴴ) := by
  rw [resolvent_conjTranspose H hH]
  unfold resolvent
  set A := z • (1 : Matrix n n ℂ) - H
  set B := star z • (1 : Matrix n n ℂ) - H
  have hBA : B - A = (star z - z) • (1 : Matrix n n ℂ) := by
    simp only [A, B]
    rw [sub_sub_sub_cancel_right, ← sub_smul]
  have hAinv : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hBinv : B * B⁻¹ = 1 := mul_nonsing_inv B hB
  have key : A⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hBinv, Matrix.mul_one, hAinv,
      Matrix.one_mul]
  rw [← key, hBA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- **The optical theorem on a finite substrate.** For any state `v`, the absorptive part of the
forward amplitude is the squared norm of the amplitude into all final states. -/
theorem optical (H : Matrix n n ℂ) (hH : H.IsHermitian) (z : ℂ)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - H).det)
    (hB : IsUnit (star z • (1 : Matrix n n ℂ) - H).det) (v : n → ℂ) :
    star v ⬝ᵥ (resolvent H z *ᵥ v) - star v ⬝ᵥ ((resolvent H z)ᴴ *ᵥ v) =
      (star z - z) * ∑ f, (Complex.normSq (((resolvent H z)ᴴ *ᵥ v) f) : ℂ) := by
  have h := resolvent_sub_adjoint H hH z hA hB
  set G := resolvent H z
  rw [← dotProduct_sub, ← sub_mulVec, h, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec]
  congr 1
  have hw : star v ᵥ* G = star (Gᴴ *ᵥ v) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [dotProduct_mulVec, hw]
  unfold dotProduct
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]

/-- **The optical theorem at `z = E + iε`.** The absorptive part is `−2iε` times the inclusive
sum over final states. -/
theorem optical_im (H : Matrix n n ℂ) (hH : H.IsHermitian) (E ε : ℝ)
    (hA : IsUnit (((E : ℂ) + ε * Complex.I) • (1 : Matrix n n ℂ) - H).det)
    (hB : IsUnit (star ((E : ℂ) + ε * Complex.I) • (1 : Matrix n n ℂ) - H).det) (v : n → ℂ) :
    star v ⬝ᵥ (resolvent H ((E : ℂ) + ε * Complex.I) *ᵥ v) -
        star v ⬝ᵥ ((resolvent H ((E : ℂ) + ε * Complex.I))ᴴ *ᵥ v) =
      -(2 * ε * Complex.I) *
        ∑ f, (Complex.normSq (((resolvent H ((E : ℂ) + ε * Complex.I))ᴴ *ᵥ v) f) : ℂ) := by
  rw [optical H hH _ hA hB v]
  congr 1
  apply Complex.ext <;> simp
  ring

open scoped ComplexOrder in
/-- **Invertibility off the real axis.** For Hermitian `H` and `Im z ≠ 0`, `z − H` is invertible:
a null vector would make `⟨v, H v⟩ = z ⟨v, v⟩` non-real. -/
theorem isUnit_det_of_im (H : Matrix n n ℂ) (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (z • (1 : Matrix n n ℂ) - H).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 : z • v = H *ᵥ v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv
  have hc : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, hH.eq, ← dotProduct_mulVec]
  have hcz : star v ⬝ᵥ (H *ᵥ v) = z * (star v ⬝ᵥ v) := by
    rw [← h1, dotProduct_smul, smul_eq_mul]
  have hr : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv0
  have hre : 0 < (star v ⬝ᵥ v).re := (Complex.lt_def.1 hr).1
  have him0 : (star v ⬝ᵥ v).im = 0 := ((Complex.lt_def.1 hr).2).symm
  have himc : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
    have := congrArg Complex.im hc
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [hcz, Complex.mul_im, him0, mul_zero, zero_add] at himc
  rcases mul_eq_zero.1 himc with h | h
  · exact hz h
  · exact (ne_of_gt hre) h

/-- **The optical theorem at `z = E + iε`, `ε ≠ 0`, with no further hypotheses.** -/
theorem optical_of_ne (H : Matrix n n ℂ) (hH : H.IsHermitian) (E : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (v : n → ℂ) :
    star v ⬝ᵥ (resolvent H ((E : ℂ) + ε * Complex.I) *ᵥ v) -
        star v ⬝ᵥ ((resolvent H ((E : ℂ) + ε * Complex.I))ᴴ *ᵥ v) =
      -(2 * ε * Complex.I) *
        ∑ f, (Complex.normSq (((resolvent H ((E : ℂ) + ε * Complex.I))ᴴ *ᵥ v) f) : ℂ) :=
  optical_im H hH E ε (isUnit_det_of_im H hH (by simpa using hε))
    (isUnit_det_of_im H hH (by simpa using hε)) v

end E8Action.InclusiveRate
