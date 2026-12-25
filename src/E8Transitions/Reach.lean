import E8Transitions.TickSpeeds

/-!
# How far ticks reach in each direction

The largest term of `1/α` in `E8Substrate.Impedance` is `43 π`. One reading is a length: the edge of a disk of the width `43`, which a signal crosses in one cycle at the speed one (`E8Substrate.CapacityEnvelope`, and the paper). Do the ticks of E8 cross such a disk?

**Only along the axes.** A tick goes at most one hop, and this is along an axis (`TickSpeeds.speeds`). `side`: toward the middle between two axes each tick brings at most `1/√2` of a hop. `side_word`: so `n` ticks, in any order, bring at most `n/√2` hops.
* `not_crossed`: in no number of ticks does a word of ticks go as many hops in this direction. So the disk is not crossed in one cycle.
* What `43` ticks reach is a body with flat sides (twelve of them, one for each link of space). Its widest loop in a plane has the edge `2√2 · 43`, near `121.6`, and not `43 π`, near `135.1` (numerical, `tools/tick_reach.py`).
* A mean over all directions does not help: the mean reach is `0.87` of a hop for each tick, and not one.

**So the bound of `CapacityEnvelope` is right and is not reached.** It takes the speed one in every direction. The other reading of `43 π` is a phase: a line turns by at most `π` in one tick (`E8Action.AlignedRestPhase.line_phase_bound`). It needs no disk and no direction, and light on the links has it too (`E8Action.CouplingCount`).
-/

namespace E8Transitions.Reach
open E8Substrate E8Substrate.Lattices E8Action.ClockRing TickSpeeds Space

/-- **Toward the middle of two axes** a tick brings at most `2`, where one hop along an axis is `2`. The direction `(±1, ±1, 0)` has the length `√2`. -/
theorem side : ∀ r ∈ ticks, ∀ i j : Fin 3, i ≠ j → |place r i| + |place r j| ≤ 2 := by decide +kernel

/-- For each word of ticks. -/
theorem side_word (L : List V) (h : ∀ r ∈ L, r ∈ ticks) {i j : Fin 3} (ne : i ≠ j) : |place L.sum i| + |place L.sum j| ≤ 2 * L.length := by
  induction L with
  | nil => simp [place, pairing]
  | cons r L ih =>
    have a := side r (h r (by simp)) i j ne
    have b := ih fun s hs => h s (by simp [hs])
    rw [List.sum_cons, place_add, Pi.add_apply, Pi.add_apply, List.length_cons]
    push_cast
    linarith [abs_add_le (place r i) (place L.sum i), abs_add_le (place r j) (place L.sum j)]

/-- **The disk is not crossed.** The part of a word of `n ≥ 1` ticks along `(1, 1, 0)/√2` is less than `n` hops. `place` is in half hops. -/
theorem not_crossed (L : List V) (h : ∀ r ∈ L, r ∈ ticks) (ne : L ≠ []) : ((place L.sum 0 + place L.sum 1 : ℤ) : ℝ) / √2 / 2 < L.length := by
  have w : ((place L.sum 0 + place L.sum 1 : ℤ) : ℝ) ≤ 2 * L.length := by
    exact_mod_cast (add_le_add (le_abs_self _) (le_abs_self _)).trans (side_word L h (by decide))
  have n0 : (0 : ℝ) < L.length := by exact_mod_cast List.length_pos_of_ne_nil ne
  have s : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [div_lt_iff₀ two_pos, div_lt_iff₀ (by positivity)]
  nlinarith

end E8Transitions.Reach
