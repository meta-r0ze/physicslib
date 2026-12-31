import E8Transitions.HeldSpin

/-!
# What a quark feels when the relation of its two walls is turned

A quark is held by the join of its two walls (`W β`). Turn one wall forward and the other one back by the angle `θ` (`walls`).

* `motion_same`: the motion does not see it. `hold_turned`: **only the hold does, and it is turned by `2 θ`.** So a turn that is alike at all places is only a new name for the hold.
* `slope`: **if the turn is not the same at the two ends of a hop, the hop reads the difference by its spin.** For a hop along `j` with the momentum `k` and the difference `δ` this is exact: `2 sin k` goes to `2 sin k cos δ` for the motion, and `2 cos k sin δ` comes in with the spin along `j`.
* `half`: so for a turn of the hold by `φ` the spin is read with one half of its slope.

**This is how a pair with no colour is taken hold of.** Such a pair sits between the two walls of a quark, one part at each, so what it changes is the hold. If it goes with a slope, a quark reads it by its spin along the slope, with the factor one half. A change of the label at one wall reads the same thing
(`E8Action.ConfinedAxialCurrent.vertex_split`). So both see the spin that a quark keeps (`HeldSpin.kept`), and no law for a current is asked for.

In standard terms this is the coupling of a pion by the axial current, with `1/(2f)`. The price of a slope of the hold is `f²/2`, and it is a number of the pair and not of the quark.

**Premise.** That the pair which leaves is a turn of the hold.
-/

noncomputable section
namespace E8Transitions.WallTurn
open Matrix Complex E8Action.ConcreteFermion

/-- One wall forward and the other one back. -/
def walls (θ : ℝ) : Spin := (Real.cos θ : ℂ) • 1 + (I * Real.sin θ) • gamma

theorem back (θ : ℝ) : (walls θ)ᴴ = walls (-θ) := by
  have g : gammaᴴ = gamma := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma, conjTranspose_apply]
  unfold walls
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, g]
  simp [Real.cos_neg, Real.sin_neg, -ofReal_cos, -ofReal_sin]

theorem gamma_two : gamma * gamma = (1 : Spin) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

/-- Turns add up. -/
theorem add (a b : ℝ) : walls a * walls b = walls (a + b) := by
  unfold walls
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, gamma_two, Real.cos_add, Real.sin_add, ofReal_sub, ofReal_add, ofReal_mul, ofReal_sin, ofReal_cos]
  have i : (I : ℂ) * I = -1 := I_mul_I
  match_scalars
  · linear_combination (Complex.sin a * Complex.sin b) * i
  · ring

theorem way_same (j : Fin 3) (θ : ℝ) : walls θ * alpha j = alpha j * walls θ := by
  have g : gamma * alpha j = alpha j * gamma := by
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [gamma, alpha, Matrix.mul_apply, Fin.sum_univ_four]
  unfold walls
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, g]

/-- **The motion does not see the turn.** -/
theorem motion_same (j : Fin 3) (θ : ℝ) : (walls θ)ᴴ * alpha j * walls θ = alpha j := by
  rw [back, way_same, mul_assoc, add]
  simp [walls]

/-- **The hold is turned by two times the angle.** -/
theorem hold_turned (θ : ℝ) : (walls θ)ᴴ * beta * walls θ = beta * walls (2 * θ) := by
  have g : gamma * beta = -(beta * gamma) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [gamma, beta, Matrix.mul_apply, Fin.sum_univ_four]
  have f : walls (-θ) * beta = beta * walls θ := by
    unfold walls
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, g, Real.cos_neg, Real.sin_neg]
    push_cast
    module
  rw [back, f, mul_assoc, add, two_mul]

/-- **A hop reads the slope of the turn by its spin.** Forward with the phase `k` and back, over ends that differ by `δ`. -/
theorem slope (j : Fin 3) (k δ : ℝ) :
    exp (k * I) • (alpha j * walls δ) - exp (-(k * I)) • (alpha j * walls (-δ)) =
      (2 * I) • (((Real.sin k * Real.cos δ : ℝ) : ℂ) • alpha j + ((Real.cos k * Real.sin δ : ℝ) : ℂ) • HeldSpin.spin j) := by
  have e : exp (-(k * I)) = Real.cos k - Real.sin k * I := by
    rw [show -((k : ℂ) * I) = ((-k : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  unfold walls HeldSpin.spin
  simp only [mul_add, mul_smul_comm, mul_one, Real.cos_neg, Real.sin_neg]
  push_cast
  have i : (I : ℂ) * I = -1 := I_mul_I
  match_scalars
  · linear_combination (2 * Real.cos k * Real.cos δ - 2 * Real.cos k * Real.cos δ : ℂ) * i
  · linear_combination (0 : ℂ) * i

/-- **One half of the slope of the hold.** If the hold is turned by `φ`, the walls are turned by `φ/2`. -/
theorem half (φ : ℝ) : (walls (φ / 2))ᴴ * beta * walls (φ / 2) = beta * walls φ := by
  rw [hold_turned]; congr 2; ring

end E8Transitions.WallTurn
