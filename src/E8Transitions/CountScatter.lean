import E8Transitions.Ceiling

/-!
# A small `Λ` from the scatter of the count?

If volume counts events, and `Λ` belongs to the volume, then `Λ` is as large as one over the uncertainty of the volume. If `N` events scatter by `√N`, this is `1/√N`, and it falls as `1/t²`. How much does a count of E8 scatter?

**In step with `√N`, and much less if the cone is that of light. By a numerical count** (`tools/cone_count.py`), for the events in the past cone of a point, `n` ticks deep. Light goes `1/√3` of a hop for each tick (`LinkShift.light_pace`). One hop is the most that any message can go.

| Over `n²` | Cone of light | Cone of one hop |
| --- | --- | --- |
| `√N` | `0.63` | `1.45` |
| Scatter over random centres | about `0.04` | about `0.20` |

So the scatter is a fixed part of `√N`: a fifteenth for light and a seventh for one hop. It is not proved here.

**But it is a steady number.** For one centre the difference over `n²` settles, and for a node it changes only as the logarithm of `n`. So it is a term `c/t²` and not a chance that changes its sign.
* `steady_solves`: matter with `Λ = c/t²` has the solution `a³ ∝ t²`, for each `c`. `steady_share`: the share of `Λ` is `3c/4` at all times.
* `as_matter`: so the growth is that of matter alone. The slowing is `1/2` and the rate times the age is `2/3`. **Such a `Λ` never takes over, and nothing speeds up.**

So the size goes the right way with time, and the history does not. For light the size is small too. What would help is a count whose scatter changes with time by itself, as for events that are not on a lattice. E8 has none here.

**Premises of the idea:** `Λ` belongs to the four-volume, and an uncertainty of the one gives an uncertainty of the other. Neither is derived.
-/

noncomputable section
namespace E8Transitions.CountScatter

/-- **The solution.** With `a³ = A t²` the rate is `2/(3t)`, the matter is `(4/3 − c) A / a³`, and the law holds with `Λ = c/t²`. -/
theorem steady_solves {A t a : ℝ} (c : ℝ) (ht : 0 < t) (hA : 0 < A) (h : a ^ 3 = A * t ^ 2) : 3 * (2 / (3 * t)) ^ 2 = (4 / 3 - c) * A / a ^ 3 + c / t ^ 2 := by
  rw [h]; field_simp; ring

/-- **The share does not change.** -/
theorem steady_share {t : ℝ} (c : ℝ) (ht : 0 < t) : c / t ^ 2 / (3 * (2 / (3 * t)) ^ 2) = 3 * c / 4 := by field_simp; ring

/-- **As matter alone**: the slowing and the rate times the age of `t ^ (2/3)`. -/
theorem as_matter {t : ℝ} (ht : 0 < t) : -(t ^ (2 / 3 : ℝ) * (2 / 3 * (2 / 3 - 1) * t ^ (2 / 3 - 2 : ℝ))) / (2 / 3 * t ^ (2 / 3 - 1 : ℝ)) ^ 2 = 1 / 2 ∧
    t * (2 / 3 * t ^ (2 / 3 - 1 : ℝ)) / t ^ (2 / 3 : ℝ) = 2 / 3 := by
  have := Ceiling.power_slowing (k := 2 / 3) (by norm_num) ht
  exact ⟨this.1.trans (by norm_num), this.2⟩

/-- **A filler that thins as a power is tame**, if it thins at all. With `3H² = ρ` and `ρ` as `a ^ (k − 3)` the length goes as `t ^ (2/(3 − k))`: this has the rate `p/t`, and `3 (p/t)²` goes as that power of the length. -/
theorem thinning_is_power {k t : ℝ} (hk : k < 3) (ht : 0 < t) : (t ^ (2 / (3 - k))) ^ (k - 3) = 1 / t ^ 2 := by
  have : 3 - k ≠ 0 := by linarith
  rw [← Real.rpow_mul ht.le, show 2 / (3 - k) * (k - 3) = -2 by field_simp; ring, Real.rpow_neg ht.le, Real.rpow_two, one_div]

end E8Transitions.CountScatter
