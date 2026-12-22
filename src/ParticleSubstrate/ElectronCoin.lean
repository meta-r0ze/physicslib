import ParticleSubstrate.RefreshCost

/-!
# The coin that gives the electron unit

`RowRecord.serial_unit_iff` asks which occupied state turns `1/43` per tick, that is, which has energy
one in electron units. At rest the aligned walk has one free number, its on-site coin `m₀`. The rates
are fixed (`FixedWalk.fixed_unique`).

* `clock_roots_unit`: the twelve roots that move the clock contribute exactly 1 at rest.
* `coin_one_leaves_silent`: a coin of 1 cancels them. What is left is the twelve silent roots, `√2`.
* `unit_gap_iff`: the light level is one exactly at `m₀ = 1` or at its mirror `1 + 2√2`.
* `electron_state`: at `m₀ = 1` the state is explicit and has energy 1. Its heavy partner has energy 2.

Premise (coin one): the electron's coin cancels the clock roots and nothing else. The coin then equals
the wall hop, which also has strength 1. The rates alone do not select it.

These are statements about the walk's Hamiltonian. The serial tick applies the roots and the coin one
after the other, and its level at `m₀ = 1` is 0.999912 (numerical), a step-size effect. An exact unit
there needs `m₀ = 0.999907`.
-/
noncomputable section
namespace ParticleSubstrate.ElectronCoin
open Matrix E8Action E8Action.DetuningGap FixedWalk RefreshCost E8Action.Execution.MovingRecord

theorem clock_roots_unit : 6 * fixedRates 0 + 6 * fixedRates 1 = 1 := by
  norm_num [fixedRates]

theorem coin_one_leaves_silent :
    fixedWilsonPoint - 1 = 12 * fixedRates 2 ∧ fixedWilsonPoint - 1 = Real.sqrt 2 := by
  constructor <;> rw [fixedWilsonPoint_eq]
  · simp [fixedRates]; ring
  · ring

/-- The light level is one exactly at detuning `±√2`. -/
theorem gap_one_iff (δ : ℝ) : lightGap δ = 1 ↔ δ ^ 2 = 2 := by
  have h := gap_relation δ
  constructor
  · intro h1; rw [h1] at h; linarith
  · intro h2
    have h0 := (gap_le δ).1
    nlinarith

/-- **The unit level fixes the coin**, up to the mirror detuning. -/
theorem unit_gap_iff (m : ℝ) :
    lightGap (fixedWilsonPoint - m) = 1 ↔ m = 1 ∨ m = 1 + 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [gap_one_iff, fixedWilsonPoint_eq]
  constructor
  · intro h
    have h' : (m - 1) * (m - (1 + 2 * Real.sqrt 2)) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h' | h'
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> nlinarith

/-- **The electron's state**: at coin one the light mode of the walk at rest has energy one. -/
theorem electron_state :
    WilsonRoots.hamiltonian fixedRates 1 0 *ᵥ evenSpin (lightMode (1/2) (Real.sqrt 2)) =
      evenSpin (lightMode (1/2) (Real.sqrt 2)) := by
  have h := aligned_light 1
  have hg : lightGap (Real.sqrt 2) = 1 :=
    (gap_one_iff _).mpr (Real.sq_sqrt (by norm_num))
  simp only [coin_one_leaves_silent.2, hg, Complex.ofReal_one, one_smul] at h
  exact h

end ParticleSubstrate.ElectronCoin
