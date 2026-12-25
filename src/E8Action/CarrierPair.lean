import E8Action.ForwardStep
import E8Action.LinkRate

/-!
# Light and the forward step

The massless fermion of `ForwardStep` goes `1/√3` of a hop for each tick. Light must keep up with it.

**The link rule does not.** `LinkRate.slow`: for each price `g < 1/2` light goes less than half a hop for each update. `link_falls_behind`: along an axis, at the same wave with less than `2π/3` for each hop, the fermion turns faster for each such `g`. In long waves they agree only at `g = 2/3`, and there a
field runs away (`LinkRate.top_runs`). So **the rule with a rate on each link and the forward step cannot be the light and the fermion of one world.**

**Two massless carriers do.** Let two carriers move together, each with half of the momentum. Their joint record is a matrix `B` on `Spin`, and a tick takes it to `U B Uᴴ`.
* `pair_turns`: a `B` that anticommutes with the turn of the step goes to `U² B`. So it has twice the phase of one carrier at half of the momentum.
* `two_transverse`: for a wave along an axis, the two `α` across the axis are such records. These are two transverse waves.
* `pair_cone`: the exact light cone of the pair is `3 sin²(ω/4) = Σ sin²(kⱼ/4)`. In long waves it is that of the fermion, so the speed is the same in all directions and nothing is set by hand.

**A limit of this reading.** In `U B Uᴴ` the second carrier goes the opposite way, so the phase follows the offset of the two carriers and not their common motion (`CornerStep.offset_wave`). For a wave that travels as a whole the record is `U M Uᵀ` (`CornerStep.pair_wave`). The speed is the same, but the two directions across the axis have to be shown again for it.

**Not derived.** That such a pair is the record on a link. That it is prepared, that the two carriers stay together, and what it costs. The `β` and `side` records turn in the same way, so they have to be told apart from light.
-/

noncomputable section
open Matrix
namespace E8Action.CarrierPair
open ConcreteFermion ForwardStep

/-- **The fermion is faster than light on links.** `2 h` is the phase for each hop. -/
theorem link_falls_behind {g h ω ω' : ℝ} (g1 : g < 1 / 2) (h0 : 0 < h) (h1 : h < Real.pi / 3) (w1 : ω ≤ Real.pi) (link : 1 - Real.cos ω = 2 * g * (1 - Real.cos h)) (w0' : 0 ≤ ω')
    (fermion : Real.cos ω' = mean (Pi.single 0 (2 * h))) : ω < ω' := by
  have a : ω < h := LinkRate.slow g1 h0 (by linarith [Real.pi_pos]) w1 link
  refine a.trans ?_
  by_contra c
  have b : Real.cos h ≤ Real.cos ω' := Real.cos_le_cos_of_nonneg_of_le_pi w0' (by linarith [Real.pi_pos]) (not_lt.1 c)
  have p : 1 / 2 < Real.cos h := by
    rw [← Real.cos_pi_div_three]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) h1
  have q : Real.cos h < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h0
  rw [fermion] at b
  simp [mean, Real.cos_two_mul] at b
  nlinarith

/-- **A record of two carriers turns twice.** -/
theorem pair_turns (k : Fin 3 → ℝ) (B : Spin) (h : B * turn k = -(turn k * B)) : walk k * B * (walk k)ᴴ = walk k * walk k * B := by
  have : B * (walk k)ᴴ = walk k * B := by
    rw [walk_adjoint, walk, mul_sub, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h, mul_one, one_mul, smul_neg, sub_neg_eq_add]
  rw [mul_assoc, this, ← mul_assoc]

/-- The phase of two turns. -/
theorem twice (k : Fin 3 → ℝ) {v : Fin 4 → ℂ} {ω : ℝ} (e : walk k *ᵥ v = Complex.exp (-(Complex.I * ω)) • v) : (walk k * walk k) *ᵥ v = Complex.exp (-(Complex.I * ((2 * ω : ℝ) : ℂ))) • v := by
  rw [← mulVec_mulVec, e, mulVec_smul, e, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Two transverse records** for a wave along the third axis. -/
theorem two_transverse (t : ℝ) : ∀ j : Fin 3, j ≠ 2 → alpha j * turn (Pi.single 2 t) = -(turn (Pi.single 2 t) * alpha j) := by
  intro j hj
  fin_cases j
  · ext x y; fin_cases x <;> fin_cases y <;> simp [turn, five, alpha, Matrix.mul_apply, Fin.sum_univ_four]
  · ext x y; fin_cases x <;> fin_cases y <;> simp [turn, five, alpha, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · exact absurd rfl hj

/-- **The light cone of the pair.** Each carrier has half of the momentum and half of the phase `ω`. -/
theorem pair_cone (k : Fin 3 → ℝ) (ω : ℝ) : Real.cos (ω / 2) = mean (fun j => k j / 2) ↔ 3 * Real.sin (ω / 4) ^ 2 = Real.sin (k 0 / 4) ^ 2 + Real.sin (k 1 / 4) ^ 2 + Real.sin (k 2 / 4) ^ 2 := by
  have := light_cone (fun j => k j / 2) (ω / 2)
  simp only [div_div] at this
  norm_num at this
  exact this

end E8Action.CarrierPair
