import Mathlib.Tactic

/-!
# Every site alike

If the start is the same at every site, two things follow without a further choice.

* `alike_stays`: it stays the same at every site. The update has no place to prefer.
* `alike_form`: its metric has one clock factor and one length factor, both the same everywhere, and nothing
  off the diagonal. The slices are flat because lattice steps commute.

So a difference between places cannot start later in an exact update. It is in the start, or in which
outcome is registered.
-/

namespace E8Transitions.Alike

/-- **Alike stays alike.** An update that commutes with a move of the lattice keeps every state that the move
leaves alone. -/
theorem alike_stays {S : Type*} (step move : S → S) (h : ∀ s, step (move s) = move (step s)) {s : S}
    (hs : move s = s) (n : ℕ) : move (step^[n] s) = step^[n] s := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Function.iterate_succ_apply', ← h, ih]

/-- **One clock and one length.** A metric on the lattice that is unchanged by every step in space, every flip
of a space axis and every swap of space axes has one time entry and one space entry, which depend on the
tick only. -/
theorem alike_form (g : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℝ)
    (steps : ∀ x w, w 0 = 0 → g (x + w) = g x)
    (flips : ∀ x k, k ≠ 0 → ∀ i j,
      g x i j = (if i = k then -1 else 1) * (if j = k then -1 else 1) * g x i j)
    (swaps : ∀ x (σ : Equiv.Perm (Fin 4)), σ 0 = 0 → ∀ i j, g x (σ i) (σ j) = g x i j) :
    ∃ N b : ℤ → ℝ, ∀ x i j,
      g x i j = if i = j then (if i = 0 then N (x 0) else b (x 0)) else 0 := by
  refine ⟨fun t => g ![t, 0, 0, 0] 0 0, fun t => g ![t, 0, 0, 0] 1 1, fun x i j => ?_⟩
  have hx : g x = g ![x 0, 0, 0, 0] := by
    have := steps x ![0, -x 1, -x 2, -x 3] rfl
    rw [← this]
    congr 1
    funext i; fin_cases i <;> simp
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, hx]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [ite_eq_right hi]
      have := swaps ![x 0, 0, 0, 0] (Equiv.swap 1 i)
        (Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hi)) 1 1
      simpa using this
  · rw [ite_eq_right hij]
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      have := flips x j hj i j
      rw [ite_eq_right hij, ite_eq_left rfl] at this
      linarith
    · have := flips x i hi i j
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij)] at this
      linarith

end E8Transitions.Alike
