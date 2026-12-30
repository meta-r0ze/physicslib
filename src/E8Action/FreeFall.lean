import E8Action.CountedEvents

/-!
# Free fall: at one site a strong field looks like a small ripple

Write the metric at a site as `diag s` with first differences `D k i j = ∂_k g_ij`.

* `one_shift_removes`: exactly one relabelling removes all the first differences. So a pull at a site is
  not a property of the site. It is a choice of names, and falling freely undoes it.
* `removal_keeps_count`: if the count is uniform near the site, that relabelling keeps the count. So it is
  one of the relabellings that cost nothing (`CountedEvents`).
* `fall_ricci`: in the names that are left, the second differences are those of a small ripple, and their
  linear Ricci tensor is the full one, for a curvature of any size.
* `traceFree_strong`: so the ripple equation at the site is the full trace-free Einstein equation.

The form of the second differences in `fallen` is the standard one for falling names. It is not derived here
from a metric.

**Premise left.** The rule at a site reads the metric to second differences, and is linear in the second
ones. For small ripples `counted_cost_unique` then fixes it.
-/

noncomputable section
namespace E8Action.FreeFall
open Finset LinearGravity CountedEvents

/-- What the relabelling `x_i ↦ x_i - ½ C_ijk x_j x_k` takes from the first differences. -/
def taken (C : Axis → Axis → Axis → ℝ) (k i j : Axis) : ℝ := C i k j + C j k i

/-- The relabelling that falls freely. -/
def fall (D : Axis → Axis → Axis → ℝ) (i j k : Axis) : ℝ := (D j i k + D k i j - D i j k) / 2

/-- **Free fall.** One relabelling, and only one, removes every first difference of the metric. -/
theorem one_shift_removes {D : Axis → Axis → Axis → ℝ} (hD : ∀ k i j, D k i j = D k j i) :
    ∃! C : Axis → Axis → Axis → ℝ, (∀ i j k, C i j k = C i k j) ∧ ∀ k i j, taken C k i j = D k i j := by
  refine ⟨fall D, ⟨fun i j k => ?_, fun k i j => ?_⟩, fun C hC => ?_⟩
  · simp only [fall]; linear_combination (-1/2 : ℝ) * hD i j k
  · simp only [taken, fall]
    linear_combination (-1/2 : ℝ) * hD k i j + (1/2 : ℝ) * hD j i k + (1/2 : ℝ) * hD i j k
  · funext i j k
    have h1 := hC.2 j i k
    have h2 := hC.2 k i j
    have h3 := hC.2 i j k
    simp only [taken] at h1 h2 h3
    simp only [fall]
    linear_combination (1/2 : ℝ) * h1 + (1/2 : ℝ) * h2 - (1/2 : ℝ) * h3 + (1/2 : ℝ) * hC.1 i j k +
      (1/2 : ℝ) * hC.1 j i k + (1/2 : ℝ) * hC.1 k i j

/-- **Falling keeps the count.** The slope of the count along `k` is `½ Σ s_i D_kii`. Where it is zero the
falling relabelling has no divergence to first order. -/
theorem removal_keeps_count (s : Vector) (D : Axis → Axis → Axis → ℝ) (k : Axis) :
    ∑ i, s i * fall D i i k = (∑ i, s i * D k i i) / 2 := by
  simp only [fall, Fin.sum_univ_four]; ring

/-- The symmetries of a curvature. -/
structure Curvature (R : Axis → Axis → Axis → Axis → ℝ) : Prop where
  flip : ∀ i j k l, R i j k l = -R j i k l
  swap : ∀ i j k l, R i j k l = R k l i j

/-- An example: a space that is curved alike in all directions, with the strength `K`. -/
theorem Curvature.round (K : ℝ) : Curvature fun i j k l =>
    K * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0)) where
  flip i j k l := by ring
  swap i j k l := by
    simp only [eq_comm (a := k), eq_comm (a := l)]; ring

/-- Ricci tensor of a curvature. -/
def curvatureRicci (s : Vector) (R : Axis → Axis → Axis → Axis → ℝ) (i j : Axis) : ℝ :=
  ∑ k, s k * R k i k j

/-- Second differences of the metric in falling names: `g_ij = s_ij - ⅓ R_ikjl x_k x_l`. -/
def fallen (R : Axis → Axis → Axis → Axis → ℝ) : Axis → Axis → Ripple :=
  fun k l i j => -(R i k j l + R i l j k) / 3

/-- **The linear Ricci tensor of the fallen metric is the full one.** No smallness is used. -/
theorem fall_ricci (s : Vector) {R : Axis → Axis → Axis → Axis → ℝ} (hR : Curvature R) (i j : Axis) :
    ricci s (fallen R) i j = curvatureRicci s R i j := by
  have last (a b c d) : R a b c d = -R a b d c := by rw [hR.swap, hR.flip, hR.swap d c a b]
  have same (a c d) : R a a c d = 0 := by have := hR.flip a a c d; linarith
  unfold ricci curvatureRicci fallen
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [same k j i, same k i j, last k i j k, last k j i k, hR.swap k j k i, hR.flip i k j k,
    last k i j k]
  ring

/-- **Strong fields.** The ripple equation at a falling site is the full trace-free Einstein equation. -/
theorem traceFree_strong (s : Vector) {R : Axis → Axis → Axis → Axis → ℝ} (hR : Curvature R) :
    TraceFree s (fallen R) ↔ ∀ i j, curvatureRicci s R i j =
      if i = j then s i * (∑ k, s k * curvatureRicci s R k k) / 4 else 0 := by
  simp only [TraceFree, fall_ricci s hR]

end E8Action.FreeFall
