import E8Transitions.HeldSpin

/-!
# What part of a hop sees the spin? One over two times the hold

A record hops from the motion `V` to the motion `U` with the same rate `E` and the same hold `W`. What the hop writes on the link along `j` is read between the two states.

* `writes`: **it has two parts: the mean motion, which does not see the spin, and the change of the motion across the spin.** Both have the same factor.
* `share`: normed, the factor is `1/(2 E)`. At rest `E` is the hold, so **the spin of a record is seen with one over two times its hold.**
* `pair`: two records that read each other by their spins do so with the product of the two factors. So the price goes as one over the product of the two holds.

This is why a part that holds more pays less for its spin. In standard terms it is the magnetic price of a flip. It is the form that HadronConstants `SpinFlip` takes for quarks that are not alike, and the size of the price is not in it.

**Limits.** Upper waves, the same rate before and after.
-/

noncomputable section
namespace E8Transitions.SpinShare
open Matrix Complex E8Action.ConcreteFermion HeldSpin

/-- The change `d` of the motion across the spin, along `j`. -/
def across (d : Fin 3 → ℝ) (j : Fin 3) : Spin := (d (j + 1) : ℂ) • spin (j + 2) - (d (j + 2) : ℂ) • spin (j + 1)

set_option maxHeartbeats 1600000 in
/-- **What a hop writes.** -/
theorem writes (V U : Fin 3 → ℝ) (W E : ℝ) (j : Fin 3) :
    rest * (turn U W E)ᴴ * alpha j * turn V W E * rest = ((E + W : ℝ) : ℂ) • (((V j + U j : ℝ) : ℂ) • rest + I • (across (V - U) j * rest)) := by
  have i : (I : ℂ) ^ 2 = -1 := I_sq
  -- the states as columns
  have t (X : Fin 3 → ℝ) : turn X W E * rest = (2 : ℂ)⁻¹ • !![(E + W : ℂ) + X 2, X 0 - I * X 1, (E + W : ℂ) + X 2, X 0 - I * X 1; X 0 + I * X 1, (E + W : ℂ) - X 2, X 0 + I * X 1, (E + W : ℂ) - X 2;
      (E + W : ℂ) - X 2, -(X 0) + I * X 1, (E + W : ℂ) - X 2, -(X 0) + I * X 1; -(X 0) - I * X 1, (E + W : ℂ) + X 2, -(X 0) - I * X 1, (E + W : ℂ) + X 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [turn, rest, alpha, beta, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.one_apply] <;> ring
  have h : restᴴ = rest := by ext a b; fin_cases a <;> fin_cases b <;> simp [rest, beta, conjTranspose_apply]
  have g : rest * (turn U W E)ᴴ = (turn U W E * rest)ᴴ := by rw [conjTranspose_mul, h]
  rw [Matrix.mul_assoc (rest * (turn U W E)ᴴ * alpha j), g, t, t]
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [rest, spin, across, alpha, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, conjTranspose_apply, Matrix.vecMul, dotProduct, Complex.conj_ofNat] <;> ring_nf <;> (try simp only [i]) <;> (try ring_nf)

/-- The factor, normed by the size of the two states. -/
theorem share {W E : ℝ} (up : 0 < E + W) : (E + W) / (2 * E * (E + W)) = 1 / (2 * E) := by
  rcases eq_or_ne E 0 with h | h
  · simp [h]
  · field_simp

/-- **Two records**: one over the product of their holds, as a part of that for two alike. -/
theorem pair {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) : 1 / (2 * a) * (1 / (2 * b)) = 1 / (2 * m) * (1 / (2 * m)) * ((m / a) * (m / b)) := by
  field_simp

end E8Transitions.SpinShare
