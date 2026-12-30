import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The potential of an occupancy

`s = |φ|² ≥ 0` is an occupancy that no choice of phase changes. Put in: the cost has a term in `s` and one in `s²`, and no other (`value`). This form is a premise. `finite_states_do_not_force_quartic`: finitely many occupancies do not give it.

* `hat_iff`: two demands fix the signs. The empty state is not the state at rest, and there is a least cost at an occupancy above zero. Both hold exactly if `μ² > 0` and `λ > 0`.
* `minimum_iff`: the least cost is then at `s = μ²/(2λ)`, and nowhere else.
-/

noncomputable section
namespace E8Action.Potential

/-- s denotes |φ|²; μ2 denotes the mass-squared parameter μ². -/
def value (μ2 lam s : ℝ) : ℝ := -μ2*s + lam*s^2

theorem complete_square {μ2 lam s : ℝ} (hlam : lam ≠ 0) :
    value μ2 lam s + μ2^2/(4*lam) = lam*(s-μ2/(2*lam))^2 := by
  unfold value
  field_simp
  ring

theorem global_lower_bound {μ2 lam s : ℝ} (hlam : 0 < lam) :
    -(μ2^2/(4*lam)) ≤ value μ2 lam s := by
  have h := complete_square (μ2 := μ2) (s := s) (ne_of_gt hlam)
  have := mul_nonneg (le_of_lt hlam) (sq_nonneg (s-μ2/(2*lam)))
  linarith

theorem minimum_iff {μ2 lam s : ℝ} (hlam : 0 < lam) :
    value μ2 lam s = -(μ2^2/(4*lam)) ↔ s = μ2/(2*lam) := by
  have h := complete_square (μ2 := μ2) (s := s) (ne_of_gt hlam)
  constructor
  · intro hs
    have hp : lam*(s-μ2/(2*lam))^2 = 0 := by
      rw [← h, hs]
      ring
    have hz : (s-μ2/(2*lam))^2 = 0 :=
      (mul_eq_zero.mp hp).resolve_left (ne_of_gt hlam)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro hs
    rw [hs] at h ⊢
    simp only [sub_self] at h
    linarith

/-- **The two demands fix the signs.** -/
theorem hat_iff (μ2 lam : ℝ) :
    ((∃ s, 0 < s ∧ value μ2 lam s < value μ2 lam 0) ∧ (∃ s₀, 0 < s₀ ∧ ∀ s, 0 ≤ s → value μ2 lam s₀ ≤ value μ2 lam s)) ↔
      0 < μ2 ∧ 0 < lam := by
  constructor
  · rintro ⟨⟨s, hs, hlt⟩, s₀, h0, hmin⟩
    simp only [value] at hlt hmin
    have h2 := hmin (2 * s₀) (by linarith)
    have h1 := hmin s hs.le
    have hb : 0 < lam := by
      by_contra hb
      have hb := not_lt.1 hb
      have q : 0 ≤ μ2 * s₀ * -1 + 3 * lam * s₀ ^ 2 := by nlinarith
      have p : lam * s₀ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)
      have r : μ2 * s₀ ≤ 0 := by linarith
      have t : μ2 ≤ 0 := by by_contra t; exact absurd (mul_pos (not_le.1 t) h0) (not_lt.2 r)
      have big := hmin (s₀ + s) (by linarith)
      nlinarith [mul_pos hs h0, mul_nonneg (neg_nonneg.2 hb) (mul_pos hs h0).le, mul_nonneg (neg_nonneg.2 hb) (sq_nonneg s)]
    exact ⟨by nlinarith [mul_pos hb (mul_pos hs hs)], hb⟩
  · rintro ⟨ha, hb⟩
    have p : 0 < μ2 / (2 * lam) := by positivity
    have e := (minimum_iff (μ2 := μ2) (s := μ2 / (2 * lam)) hb).2 rfl
    refine ⟨⟨_, p, ?_⟩, _, p, fun s _ => e.le.trans (global_lower_bound hb)⟩
    rw [e]
    have : 0 < μ2 ^ 2 / (4 * lam) := by positivity
    simp [value]; positivity

/-- With the convention |φ|² = v²/2, μ² = lam v² is the minimum condition. -/
theorem vev_convention (lam v : ℝ) (hlam : 0 < lam) :
    value (lam*v^2) lam (v^2/2) = -((lam*v^2)^2/(4*lam)) := by
  apply (minimum_iff hlam).mpr
  field_simp
 

/-- Four allowed amplitudes already distinguish a sixth-order interaction from
all potentials of the stipulated quadratic-plus-quartic form. -/
theorem finite_states_do_not_force_quartic :
    ¬ ∃ μ2 lam : ℝ, ∀ i : Fin 4, (i.val : ℝ)^6 = value μ2 lam ((i.val : ℝ)^2) := by
  rintro ⟨μ2, lam, h⟩
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [value] at h1 h2 h3
  linarith

end E8Action.Potential
