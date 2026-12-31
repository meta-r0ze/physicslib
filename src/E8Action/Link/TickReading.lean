import E8Action.Link.OnePulse

/-!
# What one tick can read of a rate

A line has a phase of at most `π` in a tick (`Execution.ModeRecord.single_line_iff`). Some prices in a total are above that. Is this allowed, and can they be read?

* `shift_unseen`: **a total and the same total with whole turns added have the same step**, if the turns are whole numbers on states that the total does not mix. So no number of ticks tells the two apart. For one pair a rate of `3π` and of `π` are such a case.
* `read_if_close`: rates that are less than a whole turn apart are told apart by the step.
* `lines_read`: lines that are read each for itself give each rate from `0` to `π`. So `n` lines have room for a sum of `n π`, and the phase of the whole gives the sum only up to whole turns.

**The rule.**
1. A price above `π` is allowed in a total. The pulse keeps the total itself, and not its phase (`OnePulse.pulse_keeps`, `no_whole_turn`). So two bills in one total may be held against each other, whatever their size.
2. **But no such price can be taken from what a step does.** "The sign turns, so the rate is a line" gives `π` up to whole turns, and nothing gives three lines.
3. More than one line needs parts that are read each for itself. Alternatives of one part are no lines: they share one phase.
-/

noncomputable section
namespace E8Action.TickReading
open Matrix OnePulse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Whole turns are not seen**, in one tick or in many. `N` counts the turns on each state. -/
theorem shift_unseen (H : Matrix ι ι ℂ) (N : ι → ℤ) (c : Commute H (diagonal fun i => (N i : ℂ))) :
    pulse (H + (2 * Real.pi : ℂ) • diagonal fun i => (N i : ℂ)) = pulse H := by
  have one : NormedSpace.exp ((-Complex.I) • ((2 * Real.pi : ℂ) • diagonal fun i => (N i : ℂ))) = (1 : Matrix ι ι ℂ) := by
    have e : (-Complex.I) • ((2 * Real.pi : ℂ) • diagonal fun i => (N i : ℂ)) = diagonal fun i => (((-N i : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    rw [e, Matrix.exp_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_int_mul_two_pi_mul_I]
  rw [pulse, smul_add, Matrix.exp_add_of_commute _ _ (((c.smul_right _).smul_right _).smul_left _), one, mul_one, pulse]

/-- **Rates that are close are told apart.** -/
theorem read_if_close {E F : ℝ} (close : |E - F| < 2 * Real.pi) (same : Complex.exp (-(E : ℂ) * Complex.I) = Complex.exp (-(F : ℂ) * Complex.I)) : E = F := by
  obtain ⟨n, h⟩ := Complex.exp_eq_exp_iff_exists_int.1 same
  have r : E - F = -(n * (2 * Real.pi)) := by
    have := congrArg Complex.im h
    simp at this; linarith
  have p := Real.pi_pos
  rw [r, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at close
  have small : |(n : ℝ)| < 1 := by
    by_contra q
    exact absurd close (not_lt.2 (le_mul_of_one_le_left (by positivity) (not_lt.1 q)))
  have z : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast small)
  rw [z] at r; simp at r; linarith

/-- **Each line for itself is read**, from `0` to `π`. -/
theorem lines_read {n : ℕ} {r s : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ Real.pi) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ Real.pi)
    (same : ∀ i, Complex.exp (-(r i : ℂ) * Complex.I) = Complex.exp (-(s i : ℂ) * Complex.I)) : r = s ∧ ∑ i, r i ≤ n * Real.pi := by
  constructor
  · funext i
    refine read_if_close ?_ (same i)
    rw [abs_lt]
    constructor <;> linarith [(hr i).1, (hr i).2, (hs i).1, (hs i).2, Real.pi_pos]
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hr i).2

end E8Action.TickReading
