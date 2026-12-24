import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-!
# Can one tick be a stretch of the lattice?

* `doubling`: on the lattice `x ↦ 2x` merges nothing but leaves nodes with no node before them. So it keeps
  Conservation and breaks Causality. `doubling_torus`: on the circle of phases the same map reaches
  everything but merges `0` with `1/2`. It keeps Causality and breaks Conservation.
* `no_even_stretch`: a lattice map that merges nothing and reaches everything has determinant `±1`. If it
  stretches the three space directions alike by `s` and the tick by `u`, then `s = ±1`.
* `whole_rate`: a reversible linear rule with whole coefficients for the number of sites, `n_next = m n_now - n_last`, does not
  grow by a factor, or grows by more than `5/2` per tick. A small steady rate cannot come from it.

So even growth of space is not one repeated lattice map. New nodes have to come in locally.
-/

namespace E8Transitions.Stretch
open Polynomial

/-- **Doubling a lattice** merges nothing and is not onto. -/
theorem doubling {n : ℕ} [NeZero n] :
    Function.Injective (fun x : Fin n → ℤ => (2 : ℤ) • x) ∧
      ¬ Function.Surjective (fun x : Fin n → ℤ => (2 : ℤ) • x) := by
  refine ⟨fun x y h => funext fun i => ?_, fun h => ?_⟩
  · have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega
  · obtain ⟨x, hx⟩ := h fun _ => 1
    have := congrFun hx 0
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega

/-- **Doubling a circle** of `2m` phases merges `0` with the half turn. -/
theorem doubling_torus {m : ℕ} (hm : 0 < m) :
    ¬ Function.Injective (fun x : ZMod (2 * m) => 2 * x) := by
  intro h
  have e : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 2 * 0 := by
    rw [mul_zero]; exact_mod_cast ZMod.natCast_self (2 * m)
  have := h e
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd hm this) (by omega)

/-- **No even stretch.** A `4 × 4` whole-number map of determinant `1`, with stretch `s` in three directions
and `u` in the fourth, has `s = 1` or `s = -1`. -/
theorem no_even_stretch (M : Matrix (Fin 4) (Fin 4) ℤ) (s u : ℝ) (hdet : M.det = 1)
    (h : M.charpoly.map (Int.castRingHom ℝ) = (X - C s) ^ 3 * (X - C u)) : s = 1 ∨ s = -1 := by
  have ex : (X - C s) ^ 3 * (X - C u) = X ^ 4 + C (-(3 * s + u)) * X ^ 3 +
      C (3 * s ^ 2 + 3 * s * u) * X ^ 2 + C (-(s ^ 3 + 3 * s ^ 2 * u)) * X + C (s ^ 3 * u) := by
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]; ring
  rw [ex] at h
  have key : ∀ A B D E : ℝ, M.charpoly.map (Int.castRingHom ℝ) =
      X ^ 4 + C A * X ^ 3 + C B * X ^ 2 + C D * X + C E →
      ((M.charpoly.coeff 0 : ℤ) : ℝ) = E ∧ ((M.charpoly.coeff 1 : ℤ) : ℝ) = D ∧
        ((M.charpoly.coeff 2 : ℤ) : ℝ) = B ∧ ((M.charpoly.coeff 3 : ℤ) : ℝ) = A := by
    intro A B D E e
    have c (k : ℕ) := congrArg (fun p => p.coeff k) e
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [coeff_X, coeff_C, coeff_X_pow, coeff_C_mul] using c 0
    · simpa [coeff_X, coeff_C, coeff_X_pow, coeff_C_mul] using c 1
    · simpa [coeff_X, coeff_C, coeff_X_pow, coeff_C_mul] using c 2
    · simpa [coeff_X, coeff_C, coeff_X_pow, coeff_C_mul] using c 3
  obtain ⟨c0, c1, c2, c3⟩ := key _ _ _ _ h
  have d0 : M.charpoly.coeff 0 = 1 := by
    have := M.det_eq_sign_charpoly_coeff
    simpa [hdet] using this.symm
  rw [d0, Int.cast_one] at c0
  set p := M.charpoly.coeff 1
  set q := M.charpoly.coeff 2
  set r := M.charpoly.coeff 3
  -- the gap `d = (s - u)/4` has rational square and cube
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (s - u) / 4 := ⟨_, rfl⟩
  have d2 : 48 * d ^ 2 = ((3 * r ^ 2 - 8 * q : ℤ) : ℝ) := by
    push_cast; rw [c2, c3, hd]; ring
  have d3 : 64 * d ^ 3 = ((8 * p - 4 * r * q + r ^ 3 : ℤ) : ℝ) := by
    push_cast; rw [c1, c2, c3, hd]; ring
  have hs : s = -(r : ℝ) / 4 + d := by rw [c3, hd]; ring
  have rat : ∃ y : ℚ, (y : ℝ) = s := by
    by_cases h0 : d = 0
    · exact ⟨-(r : ℚ) / 4, by rw [hs, h0]; push_cast; ring⟩
    · refine ⟨-(r : ℚ) / 4 + ((8 * p - 4 * r * q + r ^ 3 : ℤ) : ℚ) / 64 /
        (((3 * r ^ 2 - 8 * q : ℤ) : ℚ) / 48), ?_⟩
      have e2 : ((3 * r ^ 2 - 8 * q : ℤ) : ℝ) / 48 = d ^ 2 := by rw [← d2]; ring
      have e3 : ((8 * p - 4 * r * q + r ^ 3 : ℤ) : ℝ) / 64 = d ^ 3 := by rw [← d3]; ring
      rw [hs]
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_ofNat, e2, e3]
      congr 1
      field_simp
  obtain ⟨y, hy⟩ := rat
  have root : y ^ 4 + r * y ^ 3 + q * y ^ 2 + p * y + 1 = 0 := by
    have : ((y ^ 4 + r * y ^ 3 + q * y ^ 2 + p * y + 1 : ℚ) : ℝ) = 0 := by
      push_cast
      rw [hy, c1, c2, c3]
      linear_combination c0
    exact_mod_cast this
  have int : IsIntegral ℤ y := by
    refine ⟨X ^ 4 + C r * X ^ 3 + C q * X ^ 2 + C p * X + C 1, by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simpa using root
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  have hz : (z : ℚ) = y := by simpa using hz
  rw [← hz] at root
  have root : z * (z ^ 3 + r * z ^ 2 + q * z + p) = -1 := by
    have : z ^ 4 + r * z ^ 3 + q * z ^ 2 + p * z + 1 = 0 := by exact_mod_cast root
    linear_combination this
  have : IsUnit z := isUnit_of_dvd_unit ⟨_, root.symm⟩ (by decide : IsUnit (-1 : ℤ))
  rw [← hy, ← hz]
  rcases Int.isUnit_iff.mp this with rfl | rfl <;> simp

/-- **Whole rules grow fast or not at all.** The reversible linear rule `n_next = m n_now - n_last` with whole `m`
has growth factor `s` with `s + 1/s = m`. Then `s = 1` or `s > 5/2`. -/
theorem whole_rate {s : ℝ} (hs : 1 ≤ s) (m : ℤ) (h : s + 1 / s = m) : s = 1 ∨ 5 / 2 < s := by
  have hp : 0 < s := by linarith
  have e : s ^ 2 + 1 = m * s := by rw [← h]; field_simp
  rcases le_or_gt m 2 with hm | hm
  · left
    have : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    nlinarith [sq_nonneg (s - 1)]
  · right
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hc)]

end E8Transitions.Stretch
