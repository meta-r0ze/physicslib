import E8Transitions.CountScatter

/-!
# Can the cost of an empty cell drift?

A cost of each empty cell that does not change drops out of the law of growth (`Growth.vacuum_price_drops`). One that falls slowly as space grows would stay, and would be a filler (`CountScatter.thinning_is_power`). Does a cell of E8 have such a cost?

**Its work is a fixed number.** In a refresh it is `16 · 171/172` services for each tick (`E8Constants.BalancedAvailability.vacuum_cell_serves`). It comes from `16`, `4` and `43`, and not from an age or from the number of cells.

**And it could not drift.** An empty cell sees only cells like itself, so its state goes on by one fixed rule. It has finitely many states.
* `no_drift`: if the rule merges no states, a cost that never goes up along the history is constant. `no_drift_up`: the same for one that never goes down.
* `patch_no_drift`: the same for a patch of empty cells that repeats in space, of any size.

A cell can not know how old the world is. **So empty space has no filler of its own.** What could change slowly has to be something that a cell counts without end, or something that comes from outside the cell: records that are left behind, or new cells.
-/

namespace E8Transitions.EmptyCell

/-- **No slow change in a finite cell.** -/
theorem no_drift {S : Type*} [Finite S] {f : S → S} (hf : Function.Injective f) (cost : S → ℝ) (s : S) (down : ∀ n, cost (f^[n + 1] s) ≤ cost (f^[n] s)) (n : ℕ) : cost (f^[n] s) = cost s := by
  have anti : Antitone fun n => cost (f^[n] s) := antitone_nat_of_succ_le down
  obtain ⟨p, hp, e⟩ : ∃ p, 0 < p ∧ f^[p] s = s := by
    have := Function.Injective.mem_periodicPts hf s
    exact Function.mem_periodicPts.1 this |>.imp fun p h => ⟨h.1, h.2⟩
  have back : f^[p * n] s = s := by rw [Function.iterate_mul]; exact Function.iterate_fixed e n
  refine le_antisymm (by simpa using anti (Nat.zero_le n)) ?_
  have := anti (Nat.le_mul_of_pos_left n hp)
  simp only [back] at this
  exact this

theorem no_drift_up {S : Type*} [Finite S] {f : S → S} (hf : Function.Injective f) (cost : S → ℝ) (s : S) (up : ∀ n, cost (f^[n] s) ≤ cost (f^[n + 1] s)) (n : ℕ) : cost (f^[n] s) = cost s := by
  have := no_drift hf (fun s => -cost s) s (fun n => neg_le_neg (up n)) n
  simpa using this

/-- **Nor in a patch** of cells, of any finite size, that goes on by its own rule. -/
theorem patch_no_drift {P A : Type*} [Finite P] [Finite A] {f : (P → A) → P → A} (hf : Function.Injective f) (cost : (P → A) → ℝ) (s : P → A) (down : ∀ n, cost (f^[n + 1] s) ≤ cost (f^[n] s)) (n : ℕ) :
    cost (f^[n] s) = cost s := no_drift hf cost s down n

end E8Transitions.EmptyCell
