import E8Transitions.HeldSpin
import E8Transitions.Filling

/-!
# What do the filled lower waves do to a record?

`Filling`: in the state of least phase all lower waves are taken, and no two carriers are in one wave. So a carrier in an upper wave trades places with the filled ones, with the price `w ≥ 0` for each of them. This changes its total.

* `lower`, `upper`: the parts of a total `V · α + W β` with the rate `E`. `half`: a filled wave less one half of all is `−(total)/(2E)`. So the trade adds the totals of the filled waves, each over its rate, with the weight `w/2`.
* `trade`: **the record is one of the same form again**, with a new motion and a new hold.
* `more_hold`: if all weights are positive, the hold never gets less, and a record with no hold of its own gets one, if one of the filled waves has a hold. `none_from_none`: if none has, it gets none.
* `at_rest`: with filled waves that come in pairs of opposite ways, the motion that they add is zero. So all that they give to a record at rest is hold.
* `no_spin`: the filled waves have no spin. So all the spin of a whole is that of what is above them, if they stay as they are.

**What the weights are.** The price of colour is `K₀` for two in one cell, less what a line costs. In a whole with no colour the part `K₀` drops out (HadronAction `VacuumRoom`), and it only adds the same number times the total over its rate to each wave. What is left has weights of both signs.
Then `more_hold` does not apply to the sum. By number (`tools/nucleon_shell.py` and the vacuum in it) most waves have more hold than without the trade, and the few near rest have less.

**Limits.** One trade for each pair of waves, and the weights `w` are given.
-/

noncomputable section
namespace E8Transitions.FilledHold
open Matrix Complex E8Action.ConcreteFermion E8Action.PinAction RootHop

/-- The lower part of a total. -/
def lower (V : Fin 3 → ℝ) (W : ℝ) : Spin := (2 : ℂ)⁻¹ • (1 - ((rate V W : ℝ) : ℂ)⁻¹ • total V W)

/-- The upper part. -/
def upper (V : Fin 3 → ℝ) (W : ℝ) : Spin := (2 : ℂ)⁻¹ • (1 + ((rate V W : ℝ) : ℂ)⁻¹ • total V W)

theorem both (V : Fin 3 → ℝ) (W : ℝ) : lower V W + upper V W = 1 := by
  unfold lower upper; module

/-- **The filled wave less one half of all.** -/
theorem half (V : Fin 3 → ℝ) (W : ℝ) : lower V W - (2 : ℂ)⁻¹ • 1 = -((2 : ℂ)⁻¹ • ((rate V W : ℝ) : ℂ)⁻¹ • total V W) := by
  unfold lower; module

/-- The motion after the trade. -/
def motionAfter {ι : Type} [Fintype ι] (w : ι → ℝ) (Vs : ι → Fin 3 → ℝ) (Ws : ι → ℝ) (V : Fin 3 → ℝ) (j : Fin 3) : ℝ := V j + ∑ i, w i / 2 * (Vs i j / rate (Vs i) (Ws i))

/-- The hold after the trade. -/
def holdAfter {ι : Type} [Fintype ι] (w : ι → ℝ) (Vs : ι → Fin 3 → ℝ) (Ws : ι → ℝ) (W : ℝ) : ℝ := W + ∑ i, w i / 2 * (Ws i / rate (Vs i) (Ws i))

/-- **The trade gives a record of the same form.** -/
theorem trade {ι : Type} [Fintype ι] (w : ι → ℝ) (Vs : ι → Fin 3 → ℝ) (Ws : ι → ℝ) (V : Fin 3 → ℝ) (W : ℝ) :
    total V W - ∑ i, (w i : ℂ) • (lower (Vs i) (Ws i) - (2 : ℂ)⁻¹ • 1) = total (motionAfter w Vs Ws V) (holdAfter w Vs Ws W) := by
  have e (i : ι) : (w i : ℂ) • (lower (Vs i) (Ws i) - (2 : ℂ)⁻¹ • 1) = -(((w i / 2 / rate (Vs i) (Ws i) : ℝ) : ℂ) • total (Vs i) (Ws i)) := by
    rw [half, smul_neg, smul_smul, smul_smul]; push_cast; congr 2
  simp only [e, Finset.sum_neg_distrib, sub_neg_eq_add]
  unfold total spatial motionAfter holdAfter
  simp only [smul_add, Finset.sum_add_distrib, Fin.sum_univ_three, smul_smul, Complex.ofReal_add, Complex.ofReal_sum, add_smul, Finset.sum_smul]
  have f (i : ι) (j : Fin 3) : ((w i / 2 * (Vs i j / rate (Vs i) (Ws i)) : ℝ) : ℂ) = ((w i / 2 / rate (Vs i) (Ws i) : ℝ) : ℂ) * (Vs i j : ℂ) := by push_cast; ring
  have g (i : ι) : ((w i / 2 * (Ws i / rate (Vs i) (Ws i)) : ℝ) : ℂ) = ((w i / 2 / rate (Vs i) (Ws i) : ℝ) : ℂ) * (Ws i : ℂ) := by push_cast; ring
  simp only [f, g]
  abel

theorem more_hold {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (Vs : ι → Fin 3 → ℝ) {Ws : ι → ℝ} (hold : ∀ i, 0 ≤ Ws i) (W : ℝ) :
    W ≤ holdAfter w Vs Ws W ∧ ((∃ i, 0 < w i ∧ 0 < Ws i) → W < holdAfter w Vs Ws W) := by
  have r (i : ι) : 0 ≤ rate (Vs i) (Ws i) := Real.sqrt_nonneg _
  have t (i : ι) : 0 ≤ w i / 2 * (Ws i / rate (Vs i) (Ws i)) := mul_nonneg (by linarith [hw i]) (div_nonneg (hold i) (r i))
  constructor
  · unfold holdAfter; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => t i]
  · rintro ⟨i, a, b⟩
    have p : 0 < rate (Vs i) (Ws i) := Real.sqrt_pos.2 (by have := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => sq_nonneg (Vs i j); positivity)
    have : 0 < ∑ i, w i / 2 * (Ws i / rate (Vs i) (Ws i)) := Finset.sum_pos' (fun i _ => t i) ⟨i, Finset.mem_univ i, by positivity⟩
    unfold holdAfter; linarith

theorem none_from_none {ι : Type} [Fintype ι] (w : ι → ℝ) (Vs : ι → Fin 3 → ℝ) : holdAfter w Vs (fun _ => 0) 0 = 0 := by simp [holdAfter]

/-- **Pairs of opposite ways add no motion.** `turn` takes each filled wave to the one that goes the other way. -/
theorem at_rest {ι : Type} [Fintype ι] {w : ι → ℝ} {Vs : ι → Fin 3 → ℝ} {Ws : ι → ℝ} (turn : Equiv.Perm ι) (weight : ∀ i, w (turn i) = w i)
    (way : ∀ i, Vs (turn i) = -Vs i) (same : ∀ i, Ws (turn i) = Ws i) (j : Fin 3) : motionAfter w Vs Ws 0 j = 0 := by
  have r (i : ι) : rate (Vs (turn i)) (Ws (turn i)) = rate (Vs i) (Ws i) := by unfold rate; rw [way, same]; simp
  have h : ∑ i, w i / 2 * (Vs i j / rate (Vs i) (Ws i)) = -∑ i, w i / 2 * (Vs i j / rate (Vs i) (Ws i)) := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp turn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [r, weight, way]; simp [neg_div]
  simp only [motionAfter, Pi.zero_apply, zero_add]
  linarith

/-- **The filled waves have no spin.** -/
theorem no_spin (V : Fin 3 → ℝ) (W : ℝ) (j : Fin 3) : (lower V W * HeldSpin.spin j).trace = 0 := by
  fin_cases j <;> simp [lower, total, spatial, HeldSpin.spin, alpha, beta, gamma, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.one_apply] <;> ring_nf

end E8Transitions.FilledHold
