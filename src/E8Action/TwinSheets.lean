import E8Action.TwinTests

/-!
# The twin of the one-dimensional walk is a second copy of the line, not a second species

`Doubling.symbol_shift` gives each wave `(k, ω)` a twin `(k + π, ω + π)`. The walk hops at each tick and never stays. So the pairs (place, tick) fall into two sheets: `x − t` even and `x − t` odd.

* `sheet_kept`: a state on one sheet stays on its sheet, for each mixing and each link field.
* `twin_on_sheet`: on a sheet the twin of a state is the state itself, up to a sign for all of it. So **on one sheet there is one species.**
* `two_sheets`: the full line is the two sheets side by side. A wave and its twin have the sum on one sheet and the difference on the other.
* `twin_unseen`: at each place the twin has the same amplitudes up to one sign. So no reading of one place tells it from the state.

**So what is the second mode?** The sheet, an address that nothing in the walk changes. A node started at one place is on one sheet. A reading of the place and the tick tells the sheets apart, so on the full line PM keeps both: they are two places and not two kinds.
PM alone does not say which line is there. In the substrate the geometry does (`ParticleSubstrate.ForwardTicks`): the root steps never go from one sheet to the other.

A step that sometimes stays (`TwinTests.Wp`, or the first-order update of Paper II) joins the sheets. There the twin is a second species.
-/

noncomputable section
namespace E8Action.TwinSheets
open TwinTests

/-- The state is on the sheet `s`. -/
def OnSheet (ψ : ℤ → Fin 2 → ℂ) (s : ℤ) : Prop := ∀ x, ¬ Even (x - s) → ψ x = 0

/-- **The sheet is kept.** -/
theorem sheet_kept (M : Matrix (Fin 2) (Fin 2) ℂ) (L R : ℤ → ℂ) {ψ : ℤ → Fin 2 → ℂ} {s : ℤ} (h : OnSheet ψ s) : OnSheet (gaugedStep M L R ψ) (s + 1) := by
  intro x hx
  have a : ψ (x - 1) = 0 := h _ (by rw [show x - 1 - s = x - (s + 1) by ring]; exact hx)
  have b : ψ (x + 1) = 0 := h _ (by
    rw [show x + 1 - s = x - (s + 1) + 2 by ring, Int.even_add]; simpa using hx)
  funext i
  fin_cases i <;> simp [gaugedStep, a, b]

/-- After `t` ticks. -/
theorem sheet_after (M : Matrix (Fin 2) (Fin 2) ℂ) (L R : ℤ → ℂ) {ψ : ℤ → Fin 2 → ℂ} {s : ℤ} (h : OnSheet ψ s) (t : ℕ) : OnSheet ((gaugedStep M L R)^[t] ψ) (s + t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sheet_kept M L R ih
    push_cast
    rwa [← add_assoc]

/-- **On a sheet the twin is the state.** -/
theorem twin_on_sheet {ψ : ℤ → Fin 2 → ℂ} {s : ℤ} (h : OnSheet ψ s) : twin ψ = ((-1 : ℂ) ^ s) • ψ := by
  funext x
  by_cases e : Even (x - s)
  · have : (-1 : ℂ) ^ x = (-1 : ℂ) ^ s := by
      rw [show x = (x - s) + s by ring, zpow_add₀ (by norm_num), e.neg_one_zpow, one_mul]
    simp [twin, this]
  · simp [twin, h x e]

/-- **Sum and difference are the two sheets.** -/
theorem two_sheets (ψ : ℤ → Fin 2 → ℂ) : OnSheet (ψ + twin ψ) 0 ∧ OnSheet (ψ - twin ψ) 1 := by
  constructor
  · intro x hx
    rw [sub_zero, Int.not_even_iff_odd] at hx
    simp [twin, hx.neg_one_zpow]
  · intro x hx
    have : Even x := by
      rw [Int.not_even_iff_odd] at hx
      simpa using hx.add_odd odd_one
    simp [twin, this.neg_one_zpow]

/-- **No reading of one place sees the twin.** -/
theorem twin_unseen (ψ : ℤ → Fin 2 → ℂ) (x : ℤ) (O : Matrix (Fin 2) (Fin 2) ℂ) : star (twin ψ x) ⬝ᵥ O.mulVec (twin ψ x) = star (ψ x) ⬝ᵥ O.mulVec (ψ x) := by
  rcases Int.even_or_odd x with e | e <;> simp [twin, e.neg_one_zpow, Matrix.mulVec_neg]

end E8Action.TwinSheets
