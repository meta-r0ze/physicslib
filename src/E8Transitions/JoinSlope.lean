import E8Transitions.HeldSpin

/-!
# How much is a quark joined? Ask what a little more hold would cost

`HeldSpin.kept`: a record keeps `(1 + 2 J)/3` of its spin, with `J` the part of its bill that joins its two walls. Here `J` is taken as a reading of its own, the join.

* `joined`: for a wave that moves, the mean of `β` is `W/E`. So `J` is this mean, and it is there for a quark in a whole too, where `W` and `E` are no single numbers.
* `slope`: **`J` is what the whole bill goes up by if each quark gets a little more hold of its own**, for one unit of it. This holds for each bill and each whole that is the least of its bill, with all that it holds: filled waves, lines and pairs.
* `at_most_one`: it is never more than one.
* `needs`: a spin that is kept to the part `k` asks for the join `(3 k − 1)/2`.

**So the open number of `g_A` is an answer of the bill, and not a shape.** No box and no wave is needed to say what it is. To find it, take the bill of a nucleon two times, with quarks that have slightly different holds.

**By number** (`tools/nucleon_shell.py`, four places, `n = 2.1`): the bill goes up by `0.0508` for a hold of `0.1` prices of a hop on each of three quarks. This is `J = 0.958`, and the spin `0.972` asks for the same.
-/

noncomputable section
namespace E8Transitions.JoinSlope
open Matrix Complex E8Action.ConcreteFermion HeldSpin

/-- **The mean of the join in a wave that moves is `W/E`.** Both sides are times the size. -/
theorem joined {V : Fin 3 → ℝ} {W E : ℝ} (rate : E ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + W ^ 2) :
    (E : ℂ) * (rest * (turn V W E)ᴴ * beta * turn V W E * rest).trace = (W : ℂ) * (rest * (turn V W E)ᴴ * turn V W E * rest).trace := by
  have r : (E : ℂ) ^ 2 = (V 0 : ℂ) ^ 2 + (V 1 : ℂ) ^ 2 + (V 2 : ℂ) ^ 2 + (W : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) rate
  simp [turn, rest, alpha, beta, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.one_apply, conjTranspose_apply]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (2 * (E : ℂ) + 2 * W) * r

/-- **The join is the slope of the bill.** `F` is the bill of a whole with all in it, `J` its join, and `s` a hold that each quark gets. `x` and `y` are the least wholes at two of them. -/
theorem slope {X : Type} (F J : X → ℝ) {s t : ℝ} {x y : X} (least : ∀ z, F x + s * J x ≤ F z + s * J z) (least' : ∀ z, F y + t * J y ≤ F z + t * J z) :
    (t - s) * J y ≤ (F y + t * J y) - (F x + s * J x) ∧ (F y + t * J y) - (F x + s * J x) ≤ (t - s) * J x :=
  ⟨by linarith [least y], by linarith [least' x]⟩

/-- **So more hold never makes a whole more joined than its slope says**: the join goes down or stays. -/
theorem falls {X : Type} (F J : X → ℝ) {s t : ℝ} (more : s < t) {x y : X} (least : ∀ z, F x + s * J x ≤ F z + s * J z) (least' : ∀ z, F y + t * J y ≤ F z + t * J z) : J y ≤ J x := by
  obtain ⟨a, b⟩ := slope F J least least'
  exact le_of_mul_le_mul_left (a.trans b) (sub_pos.2 more)

theorem at_most_one {V : Fin 3 → ℝ} {W E : ℝ} (rate : E ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + W ^ 2) (pos : 0 < E) : W / E ≤ 1 := by
  rw [div_le_one pos]
  exact (le_abs_self W).trans (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2)]) pos.le |>.trans le_rfl)

theorem needs {k J : ℝ} : k = (1 + 2 * J) / 3 ↔ J = (3 * k - 1) / 2 := by constructor <;> intro h <;> linarith

end E8Transitions.JoinSlope
