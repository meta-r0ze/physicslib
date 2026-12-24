import E8Transitions.ZipperToll

/-!
# A new node: open a gap, fill it, and let the trace go

Three steps, each of them local and reversible.

* `opens`: a zipper that starts with an empty hand leaves a gap. Every node beyond it has moved up by one. In empty
  space this is free (`ZipperToll.free_in_empty`) but for the gap itself.
* `no_silent_fill`: the gap cannot simply be filled with the reference node. A rule that fills gaps and leaves reference
  nodes alone merges the two. `fill`: with a trace it can. The gap becomes a node and one trace appears.
* `fill_undone`: a trace that comes back to a node opens the gap again. So a new node lasts only if its trace stays away.

**When growth lasts.** `trace_must_thin`: let `c` be the share of sites that fill per tick, let traces undo nodes in
proportion to their number `τ` per site, and let traces thin as `a⁻ʷ`. In the steady state `τ = 3/w` and
`3H = c (1 - 3/w)`. A trace that thins like matter (`w = 3`) stops all growth (`matter_trace_stops`). A trace that thins
like light (`w = 4`) leaves a quarter of it (`light_trace_grows`).

**Readings:** the balance in the last part is an average over many sites. That a fill leaves one trace is the least that
Conservation asks for. What the trace is, and the share `c`, are open.
-/

namespace E8Transitions.Gap
open Zipper

variable {A : Type*}

/-- **A gap opens** and the nodes beyond it move up by one. -/
theorem opens (row : ℤ → Option A) (n : ℕ) :
    (zip^[n + 1] ⟨0, none, row⟩).row 0 = none ∧
      ∀ k : ℤ, 0 < k → k ≤ n → (zip^[n + 1] ⟨0, none, row⟩).row k = row (k - 1) := by
  rw [zip_run]
  refine ⟨by simp, fun k h0 h1 => ?_⟩
  have : k ≠ 0 := h0.ne'
  simp [this, h0, h1]

/-- **A gap cannot be filled in silence.** -/
theorem no_silent_fill (step : Option A → Option A) (r : A) (gap : step none = some r)
    (keep : step (some r) = some r) : ¬ Function.Injective step := fun h =>
  Option.some_ne_none r (h (keep.trans gap.symm))

section Fill
variable [DecidableEq A] (r : A)

/-- A site and whether a trace is there. The fill swaps "gap, no trace" with "reference node, trace". -/
def fill : Equiv.Perm (Option A × Bool) := Equiv.swap (none, false) (some r, true)

theorem fill_gap : fill r (none, false) = (some r, true) := Equiv.swap_apply_left _ _

/-- **A returning trace opens the gap again.** -/
theorem fill_undone : fill r (some r, true) = (none, false) := Equiv.swap_apply_right _ _

/-- Every node without a trace is left alone. -/
theorem fill_rest {x : Option A} (h : x ≠ none) : fill r (x, false) = (x, false) :=
  Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp)

end Fill

/-- **The steady state.** Volume grows by the net fill, `3H = c (1 - τ)`. Traces are made at that rate and thin as `a⁻ʷ`. -/
theorem trace_must_thin {c H τ w : ℝ} (hw : 0 < w) (hH : H ≠ 0) (grow : 3 * H = c * (1 - τ))
    (steady : c * (1 - τ) = w * H * τ) : τ = 3 / w ∧ 3 * H = c * (1 - 3 / w) := by
  have : τ = 3 / w := by
    rw [eq_div_iff hw.ne']
    apply mul_left_cancel₀ hH
    linear_combination -steady - grow
  exact ⟨this, by rw [← this]; exact grow⟩

/-- **A trace that thins like matter stops the growth.** No steady rate but zero is left. -/
theorem matter_trace_stops {c H τ : ℝ} (grow : 3 * H = c * (1 - τ)) (steady : c * (1 - τ) = 3 * H * τ) : H = 0 := by
  by_contra hH
  have h := (trace_must_thin (by norm_num) hH grow steady).2
  norm_num at h
  exact hH h

/-- **A trace that thins like light leaves a quarter of it.** -/
theorem light_trace_grows {c H τ : ℝ} (hH : H ≠ 0) (grow : 3 * H = c * (1 - τ))
    (steady : c * (1 - τ) = 4 * H * τ) : 3 * H = c / 4 := by
  have h := (trace_must_thin (by norm_num) hH grow steady).2
  linear_combination h

end E8Transitions.Gap
