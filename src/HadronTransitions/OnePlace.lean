import HadronTransitions.PionWidth
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# How a pair ends at one place, and how a whole stays the same when one label changes

**1. Both parts at one place.** A quark and an antiquark are a pair. A link that reads one label can end them only if it reads both at once, so at one place. The state gives each two places `x`, `y` a number `ψ x y`.
* `ends`: what is read is the sum of `ψ x x`. `at_most`: its square is at most the number of places times the chance to be at one place.
* `at_rest`: **for a pair at rest it is exactly that.** Then each place counts alike. So the strength with which a pair ends goes with the root of the chance that its parts are together.

In standard terms this strength is a decay constant. `EmissionSpace` has a count for it, `1890` for the pion. That the count is this chance is a claim to be shown, and `PionWidth` has it as a premise.

**2. The rest of the whole.** One label changes, and all else stays. The amplitude is what the old state of the rest has in common with the new one.
* `same`: if the rest is the same, it is one.
* `second_order`: **if the two states of the rest differ by `d`, it is `1 − d²/2`.** So a small difference counts twice as small. `near_one`: a bound.

In standard terms this is a form factor at no momentum, and why it is one but for a second order. So `KaonSemileptonic` has its one from here, if an s and a u in the pion and the kaon leave the other part in nearly one state.
-/

noncomputable section
namespace HadronTransitions.OnePlace
open Finset

variable {P : Type} [Fintype P]

/-- What is read at one place, for all places. -/
def ends (ψ : P → P → ℂ) : ℂ := ∑ x, ψ x x

/-- The chance that both are at one place. -/
def together (ψ : P → P → ℂ) : ℝ := ∑ x, ‖ψ x x‖ ^ 2

/-- **It is at most the number of places times the chance to be together.** -/
theorem at_most (ψ : P → P → ℂ) : ‖ends ψ‖ ^ 2 ≤ Fintype.card P * together ψ := by
  have h : ‖ends ψ‖ ≤ ∑ x, ‖ψ x x‖ := norm_sum_le _ _
  have s : (∑ x, ‖ψ x x‖) ^ 2 ≤ Fintype.card P * together ψ := by
    simpa [together] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset P)) (f := fun x => ‖ψ x x‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans s

/-- **A pair at rest**: the same number at each place. -/
theorem at_rest {ψ : P → P → ℂ} {c : ℂ} (rest : ∀ x, ψ x x = c) : ‖ends ψ‖ ^ 2 = Fintype.card P * together ψ := by
  simp [ends, together, rest, mul_pow]
  ring

/-- If the parts are never together, a pair does not end so. -/
theorem never {ψ : P → P → ℂ} (h : together ψ = 0) : ends ψ = 0 := by
  have := at_most ψ
  rw [h, mul_zero] at this
  have z : ‖ends ψ‖ = 0 := by nlinarith [norm_nonneg (ends ψ), sq_nonneg ‖ends ψ‖]
  exact norm_eq_zero.1 z

section rest
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]

/-- The same rest: the whole amplitude. -/
theorem same {a : R} (one : ‖a‖ = 1) : inner ℂ a a = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, one]; norm_num

/-- **A difference `d` of the rest takes away `d²/2`.** -/
theorem second_order {a b : R} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : (inner ℂ a b : ℂ).re = 1 - ‖a - b‖ ^ 2 / 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) a b
  rw [ha, hb] at h
  have e : RCLike.re (inner ℂ a b : ℂ) = (inner ℂ a b : ℂ).re := rfl
  rw [e] at h
  linarith

theorem near_one {a b : R} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {d : ℝ} (near : ‖a - b‖ ≤ d) : 1 - d ^ 2 / 2 ≤ (inner ℂ a b : ℂ).re := by
  rw [second_order ha hb]
  have := pow_le_pow_left₀ (norm_nonneg _) near 2
  linarith

end rest

end HadronTransitions.OnePlace
