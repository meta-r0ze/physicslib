import E8Transitions.RootHop

/-!
# How much of its spin does a record keep? As much as it holds itself together

The total of a record of matter has two parts (`RootHop.total`): `V · α` moves it, and `W β` joins its two walls. The second one is what makes it one held record (`RootHop.wave_held`). Its rate is `E` with `E² = |V|² + W²`. So `W/E` is
the part of the bill that is hold, and the rest is motion.

* `kept`: **the spin at a place is `(1 + 2 W/E)/3` of the spin that the record has at rest**, in the mean over the three axes.
* `all_hold`: a record with all of its bill in the hold keeps all of its spin. `no_hold`: with no hold it keeps a third. `more_hold`: more hold is more spin.

**So the axial strength of a nucleon is a reading of how much its quarks hold.** What is read is one wall of each quark (`E8Action.ConfinedAxialCurrent.vertex_split`): a d gives its label to the reading and is a u after it. The label is counted whole, for
it is kept. The spin is not, for a part of it is in the motion. In the box of the carrier `0.74` of a quark's bill is hold (`0.826` of the spin), and with no box `0.68` (`0.784`), by number.

**The names.** `turn` is the step from the record at rest to the one that moves, not normed (`turns`, `size`). The labels of the spin are those of the record at rest.

**Limits.** One free wave of the upper kind. In a whole it is a mean over its waves, and waves of the lower kind are left out.
-/

noncomputable section
namespace E8Transitions.HeldSpin
open Matrix Complex E8Action.ConcreteFermion

/-- The spin along an axis. -/
def spin (j : Fin 3) : Spin := alpha j * gamma

/-- From rest to motion, not normed. -/
def turn (V : Fin 3 → ℝ) (W E : ℝ) : Spin := ((E + W : ℝ) : ℂ) • 1 + (∑ j, (V j : ℂ) • alpha j) * beta

/-- The upper waves at rest. -/
def rest : Spin := (1 / 2 : ℂ) • (1 + beta)

/-- **The step goes to the upper waves of the total.** -/
theorem turns {V : Fin 3 → ℝ} {W E : ℝ} (rate : E ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + W ^ 2) :
    ((∑ j, (V j : ℂ) • alpha j) + (W : ℂ) • beta) * (turn V W E * rest) = (E : ℂ) • (turn V W E * rest) := by
  have r : (E : ℂ) ^ 2 = (V 0 : ℂ) ^ 2 + (V 1 : ℂ) ^ 2 + (V 2 : ℂ) ^ 2 + (W : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) rate
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [turn, rest, alpha, beta, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.one_apply] <;> ring_nf <;> simp only [Complex.I_sq] <;> first | ring1 | linear_combination (1 / 2 : ℂ) * r | linear_combination (-1 / 2 : ℂ) * r

/-- **Its size**, by which it is normed. -/
theorem size {V : Fin 3 → ℝ} {W E : ℝ} (rate : E ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + W ^ 2) :
    rest * (turn V W E)ᴴ * turn V W E * rest = ((2 * E * (E + W) : ℝ) : ℂ) • rest := by
  have r : (E : ℂ) ^ 2 = (V 0 : ℂ) ^ 2 + (V 1 : ℂ) ^ 2 + (V 2 : ℂ) ^ 2 + (W : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) rate
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [turn, rest, alpha, beta, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.one_apply, conjTranspose_apply] <;> ring_nf <;> simp only [Complex.I_sq] <;>
    first | ring1 | linear_combination (1 / 2 : ℂ) * r | linear_combination (-1 / 2 : ℂ) * r

/-- The spin of the record that moves, read along the same axis at rest, summed over the three axes, not normed. -/
def read (V : Fin 3 → ℝ) (W E : ℝ) : ℂ := ∑ j, (rest * (turn V W E)ᴴ * spin j * turn V W E * rest * spin j).trace / 2

theorem read_is {V : Fin 3 → ℝ} {W E : ℝ} (rate : E ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + W ^ 2) : read V W E = ((2 * (E + W) * (E + 2 * W) : ℝ) : ℂ) := by
  have r : (E : ℂ) ^ 2 = (V 0 : ℂ) ^ 2 + (V 1 : ℂ) ^ 2 + (V 2 : ℂ) ^ 2 + (W : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) rate
  simp [read, turn, rest, spin, alpha, beta, gamma, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.one_apply, conjTranspose_apply]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four]
  linear_combination r

/-- **The mean over the axes: `(1 + 2 W/E)/3` of the spin at rest.** -/
theorem kept {V : Fin 3 → ℝ} {W E : ℝ} (rate : E ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + W ^ 2) (pos : 0 < E) (up : 0 < E + W) :
    read V W E / ((2 * E * (E + W) : ℝ) : ℂ) / 3 = (((1 + 2 * (W / E)) / 3 : ℝ) : ℂ) := by
  rw [read_is rate, ← Complex.ofReal_div, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
  congr 1
  field_simp

theorem all_hold {E : ℝ} (pos : 0 < E) : (1 + 2 * (E / E)) / 3 = 1 := by rw [div_self pos.ne']; norm_num

theorem no_hold (E : ℝ) : (1 + 2 * ((0 : ℝ) / E)) / 3 = 1 / 3 := by simp

theorem more_hold {a b E : ℝ} (pos : 0 < E) (h : a < b) : (1 + 2 * (a / E)) / 3 < (1 + 2 * (b / E)) / 3 := by
  have := div_lt_div_of_pos_right h pos
  linarith

end E8Transitions.HeldSpin
