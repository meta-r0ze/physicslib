import E8Transitions.PairRecords

/-!
# Can the clock give a full turn of phase?

A tick is a step and not a flow. So it keeps the phase of the whole only up to `2π`. If the phases of some new excitations add up to `2π`, the tick does not tell this state from the one with none. **Could the clock then fill the world?**

**1. The count is possible** (`four_close`). On the walk two pairs with a quarter turn for each of the four waves have together the phase `2π` and the momentum zero. So the phase and the momentum do not forbid four excitations out of the lower waves.
* `two_too_few`: two are never enough, and with the parity of `OneToTwo.one_never_two` three are out. So four is the least number.

**2. Slow records are far from it** (`many_needed`). If each has at most the phase `a`, it takes `2π / a` of them at once. A rest record with `d = 1` has `√2 / 43` for each tick, so more than `190` (`rest_needs`).

**3. No step that exists does it** (`free_never`). The walk with fixed phases on the links takes nothing from the lower waves of its own to the upper ones, at any momentum, by itself or in any number, since each carrier moves by itself. It would need a part of the update that acts on four carriers at once. The interaction in the machine (`E8Action.RegisterExchange`) acts on the units of registers and not on these waves.

**4. What PM says to it.** The bill (`PersistenceMechanics.OperationalBilling.priced_phase`) counts the phase that is not wrapped. By this reading the four are not free, and the world has four bills more than before. So one of two holds.
* The bill is right, and a tick may not use the wrap. Then **the clock gives nothing.**
* The wrap is used. Then the lower waves are not safe: from the state with no excitation there is a way to one with four that no kept number closes.

**So this is a condition on each interaction that is added, and no source that is there.** `WholeTurnSlip` takes the rule of links with it: there the slip is used in second order by waves of matter, and in first order by flows, and it is not rare.
-/

noncomputable section
namespace E8Transitions.FullTurn
open Matrix E8Action E8Action.ForwardStep E8Action.LightPrice E8Action.ConcreteFermion E8Transitions.PairBirth

/-- **Two pairs can close a full turn**, with no momentum. -/
theorem four_close (μ : ℝ) : let k := LightPrice.diagonal (Real.pi / 2)
    phase μ k + phase μ (-k) + phase μ k + phase μ (-k) = 2 * Real.pi ∧ k + -k + k + -k = 0 ∧
    Complex.exp (-(Complex.I * (phase μ k + phase μ (-k) + phase μ k + phase μ (-k) : ℝ))) = 1 := by
  intro k
  have a : phase μ k = Real.pi / 2 := by rw [phase, mean_diagonal, Real.cos_pi_div_two, mul_zero, Real.arccos_zero]
  have b : phase μ (-k) = Real.pi / 2 := by
    rw [phase, show -k = LightPrice.diagonal (-(Real.pi / 2)) from rfl, mean_diagonal, Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.arccos_zero]
  have s : phase μ k + phase μ (-k) + phase μ k + phase μ (-k) = 2 * Real.pi := by rw [a, b]; ring
  refine ⟨s, by abel, ?_⟩
  rw [s, show -(Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = -(2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- **Two are not enough.** Each wave with mass has less than half a turn. -/
theorem two_too_few {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 2) (k K : Fin 3 → ℝ) : phase μ k < Real.pi ∧ 0 < phase μ k + phase μ K ∧ phase μ k + phase μ K < 2 * Real.pi := by
  have c0 : 0 ≤ Real.cos μ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have c1 : Real.cos μ < 1 := by rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1 h0
  have lt (k : Fin 3 → ℝ) : phase μ k < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
    have := Real.arccos_eq_pi.1 h
    nlinarith [(mean_le k).2]
  have pos (k : Fin 3 → ℝ) : 0 < phase μ k := Real.arccos_pos.2 (by nlinarith [(mean_le k).1])
  exact ⟨lt k, add_pos (pos k) (pos K), by linarith [lt k, lt K]⟩

/-- **Small phases need many at once.** -/
theorem many_needed {ι : Type*} [Fintype ι] {ω : ι → ℝ} {a : ℝ} (small : ∀ i, ω i ≤ a) (full : 2 * Real.pi ≤ ∑ i, ω i) : 2 * Real.pi ≤ Fintype.card ι * a := by
  refine full.trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ ω a fun i _ => small i

/-- For rest records with `d = 1` at the physical tick: more than `190`. -/
theorem rest_needs {ι : Type*} [Fintype ι] {ω : ι → ℝ} (each : ∀ i, ω i ≤ Real.sqrt 2 / 43) (full : 2 * Real.pi ≤ ∑ i, ω i) : 190 < Fintype.card ι := by
  have h := many_needed each full
  have p := Real.pi_gt_d6
  have s : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  by_contra no
  have c : (Fintype.card ι : ℝ) ≤ 190 := by exact_mod_cast not_lt.1 no
  have t : (Fintype.card ι : ℝ) * (Real.sqrt 2 / 43) ≤ 190 * (1.4143 / 43) := by
    apply mul_le_mul c (by linarith) (by positivity) (by norm_num)
  norm_num at t p; linarith

/-- **The free step takes nothing up.** `N` is its direction: `(1 − N)/2` are its lower waves and `(1 + N)/2` its upper ones. -/
theorem free_never {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) {ω : ℝ} (hs : Real.sin ω ≠ 0) (h : U + Uᴴ = ((2 * Real.cos ω : ℝ) : ℂ) • 1) :
    (1 + direction U ω) * U * (1 - direction U ω) = 0 := by
  have sq := direction_square hs hU h
  have com : U * (1 - direction U ω) = (1 - direction U ω) * U := by
    have e := split hs h
    generalize direction U ω = N at e ⊢
    rw [e]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  rw [Matrix.mul_assoc, com, ← Matrix.mul_assoc]
  have : (1 + direction U ω) * (1 - direction U ω) = 0 := by rw [mul_sub, mul_one, add_mul, one_mul, sq]; abel
  rw [this, Matrix.zero_mul]

end E8Transitions.FullTurn
