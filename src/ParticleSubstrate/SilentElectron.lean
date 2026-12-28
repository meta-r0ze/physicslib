import ParticleSubstrate.RecordMotion

/-!
# The electron on the twelve silent roots alone

On E8 forward and backward hops give matter a fourth direction (`E8Transitions.OwnCount`). `ElectronCoin.coin_one_leaves_silent`: the coin `1` of the electron cancels just these hops, and what is left is the twelve silent roots with `W = √2`. So the twelve alone at the same price `√2/12` need no coin for the bill of the electron at rest. This module asks if that is the electron.

* `rest_unit`: yes for the wave at rest. Its bill is `1`, with no coin. `price_forced`: with no coin only the price `√2/12` gives this.
* `falls`: the coefficient of motion is `−4/9`. So the wave at rest is not the lowest one.
* `zero_wave`: **with no coin there is a wave that costs nothing**, at the momentum `π/2` along each axis, for each price. It has the charge of the electron. So a pair of them would be free, and the vacuum would fill with them.

**So the twelve need a coin.** The other coin with the unit bill at rest is `2√2`, twice the sum of the twelve (`mirror_unit`). It turns the sign of the sum about. There the coefficient of motion is `4/3` (`mirror_rises`), and the wave at rest is the lowest. This is the side `m ≥ 0` of `E8Transitions.RootHop`, where the rest wave is the lowest for each momentum (`least`).

**What is left open.** The coin is a mass that is put in, as before. The premise "coin one" of `ElectronCoin` is not saved by the twelve, and it has the same fault there (`RecordMotion.electron_not_lowest`).
-/

noncomputable section
namespace ParticleSubstrate.SilentElectron
open Matrix E8Action E8Action.ConcreteFermion WilsonRoots

/-- The silent roots alone, at the price `b`. -/
def only (b : ℝ) : Fin 3 → ℝ := ![0, 0, b]

theorem only_W (b : ℝ) : W (only b) = 12 * b := by simp [W, only]

theorem gap_one (d : ℝ) : DetuningGap.lightGap d = 1 ↔ d = Real.sqrt 2 ∨ d = -Real.sqrt 2 := by
  have s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [DetuningGap.lightGap]
  constructor
  · intro h
    have e : Real.sqrt (d ^ 2 + 1 / 4) = 3 / 2 := by linarith
    have q := Real.sq_sqrt (show 0 ≤ d ^ 2 + 1 / 4 by positivity)
    rw [e] at q
    have : (d - Real.sqrt 2) * (d + Real.sqrt 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · intro h
    have : d ^ 2 = 2 := by rcases h with h | h <;> rw [h] <;> nlinarith
    rw [this, show (2 : ℝ) + 1 / 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- **With no coin the wave at rest has the bill one.** -/
theorem rest_unit : ∃ ψ : Sites → ℂ, ψ ≠ 0 ∧ rootHamiltonian (only (Real.sqrt 2 / 12)) 0 0 *ᵥ ψ = (1 : ℂ) • ψ := by
  obtain ⟨ψ, h, e⟩ := rest_light_eigenvalue (only (Real.sqrt 2 / 12)) 0
  refine ⟨ψ, h, ?_⟩
  rw [e, only_W, (gap_one _).2 (.inl (by ring))]; simp

/-- With no coin only this price does it, up to the sign. -/
theorem price_forced (b : ℝ) : DetuningGap.lightGap (W (only b) - 0) = 1 ↔ b = Real.sqrt 2 / 12 ∨ b = -(Real.sqrt 2 / 12) := by
  rw [gap_one, only_W]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

theorem root_nine : Real.sqrt ((Real.sqrt 2) ^ 2 + 1 / 4) = 3 / 2 := by
  rw [Real.sq_sqrt (by norm_num), show (2 : ℝ) + 1 / 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **It is not the lowest wave.** -/
theorem falls : squaredSpeed (only (Real.sqrt 2 / 12)) 0 = -4 / 9 := by
  have s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have w : W (only (Real.sqrt 2 / 12)) - 0 = Real.sqrt 2 := by rw [only_W]; ring
  rw [squaredSpeed, w, (gap_one _).2 (.inl rfl), root_nine]
  simp only [velocity, curvature, only, Matrix.cons_val]
  linear_combination (Real.sqrt 2 * Real.sqrt 2 - 2) / 9 * s

/-- **The other coin**: `2√2`, twice the sum of the twelve. The bill at rest is one too. -/
theorem mirror_unit : ∃ ψ : Sites → ℂ, ψ ≠ 0 ∧ rootHamiltonian (only (Real.sqrt 2 / 12)) (2 * Real.sqrt 2) 0 *ᵥ ψ = (1 : ℂ) • ψ := by
  obtain ⟨ψ, h, e⟩ := rest_light_eigenvalue (only (Real.sqrt 2 / 12)) (2 * Real.sqrt 2)
  refine ⟨ψ, h, ?_⟩
  rw [e, only_W, (gap_one _).2 (.inr (by ring))]; simp

/-- **And there the rate rises from rest.** -/
theorem mirror_rises : squaredSpeed (only (Real.sqrt 2 / 12)) (2 * Real.sqrt 2) = 4 / 3 := by
  have s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have w : W (only (Real.sqrt 2 / 12)) - 2 * Real.sqrt 2 = -Real.sqrt 2 := by rw [only_W]; ring
  rw [squaredSpeed, w, (gap_one _).2 (.inr rfl), neg_sq, root_nine]
  simp only [velocity, curvature, only, Matrix.cons_val]
  linear_combination (Real.sqrt 2 * Real.sqrt 2 + 6) / 9 * s

/-- A quarter of a turn along each axis. -/
def quarter : Fin 3 → ℝ := fun _ => Real.pi / 2

/-- **At this momentum the twelve cancel**, the even part and the odd one. -/
theorem twelve_cancel (b : ℝ) : WilsonRoots.scalar (only b) quarter = 0 ∧ vector (only b) quarter = 0 := by
  have p : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
  have n : -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi := by ring
  constructor
  · simp [WilsonRoots.scalar, rootData, datumPhase, only, quarter, Fin.sum_univ_three, p, n]
  · funext j
    fin_cases j <;> simp [vector, rootData, datumPhase, only, quarter, Fin.sum_univ_three, p, n]

/-- **With no coin there is a wave that costs nothing**, at each price. -/
theorem zero_wave (b : ℝ) : ∃ ψ : Sites → ℂ, ψ ≠ 0 ∧ rootHamiltonian (only b) 0 quarter *ᵥ ψ = 0 := by
  obtain ⟨ψ, h, e⟩ := rest_light_eigenvalue (only b) (W (only b))
  refine ⟨ψ, h, ?_⟩
  rw [root_hamiltonian_eq, hamiltonian_rest, sub_self, DetuningGap.light_gap_zero, Complex.ofReal_zero, zero_smul] at e
  rw [root_hamiltonian_eq, WilsonRoots.hamiltonian, (twelve_cancel b).1, kinetic, (twelve_cancel b).2, sub_zero]
  simpa [PinAction.spatial] using e

end ParticleSubstrate.SilentElectron
