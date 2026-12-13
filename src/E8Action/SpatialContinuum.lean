import E8Action.ConcreteFermion
import E8Action.DetuningGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Continuum helpers for lattice momenta

At lattice momentum `k = a p` (spacing `a`, continuum momentum `p`):

* `psq`: the squared Euclidean norm `|p|²`.
* `sin_sq_close`: `|sin² x − x²| ≤ (3/4) x⁴` for `|x| ≤ 1`.

On a periodic torus of `n+1` sites, the momentum `2πc/(n+1) = a·(2πc/L)` with `a = L/(n+1)`.
The line's dispersion and its continuum limit are on the aligned-root line (ParticleSubstrate
`RootFermion.fermion_energy_uniform`, `charged_energy_uniform`); the time discretization is the
separate tick bound (`RootTick.root_tick_exp`).
-/

noncomputable section
namespace E8Action.SpatialContinuum

lemma sin_sq_close (x : ℝ) (hx : |x| ≤ 1) : |Real.sin x ^ 2 - x ^ 2| ≤ 3 / 4 * x ^ 4 := by
  have hb := Real.sin_bound hx
  have ha : |x| ^ 4 ≤ |x| ^ 3 := by
    have := pow_le_pow_of_le_one (abs_nonneg x) hx (show 3 ≤ 4 by norm_num); exact this
  have h1 : |Real.sin x - x| ≤ |x| ^ 3 / 4 := by
    have : |Real.sin x - x| ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := by
      have := abs_sub_le (Real.sin x) (x - x ^ 3 / 6) x
      simpa [abs_div, abs_pow] using this
    rw [abs_div, abs_pow] at this
    norm_num at this
    nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) 3]
  have h2 : |Real.sin x + x| ≤ 9 / 4 * |x| := by
    have : |Real.sin x + x| ≤ |Real.sin x - x| + 2 * |x| := by
      have := abs_add_le (Real.sin x - x) (2 * x)
      rw [show Real.sin x - x + 2 * x = Real.sin x + x by ring, abs_mul] at this
      simpa using this
    have h3 : |x| ^ 3 ≤ |x| := by
      have := pow_le_pow_of_le_one (abs_nonneg x) hx (show 1 ≤ 3 by norm_num); simpa using this
    linarith
  have hprod : |Real.sin x ^ 2 - x ^ 2| = |Real.sin x - x| * |Real.sin x + x| := by
    rw [← abs_mul]; congr 1; ring
  rw [hprod]
  have hx4 : x ^ 4 = |x| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  rw [hx4]
  calc |Real.sin x - x| * |Real.sin x + x| ≤ (|x| ^ 3 / 4) * (9 / 4 * |x|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 9 / 16 * |x| ^ 4 := by ring
    _ ≤ 3 / 4 * |x| ^ 4 := by nlinarith [pow_nonneg (abs_nonneg x) 4]

/-- Squared Euclidean norm. -/
def psq (p : Fin 3 → ℝ) : ℝ := ∑ j, p j ^ 2

end E8Action.SpatialContinuum
