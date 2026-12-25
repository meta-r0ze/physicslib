import E8Action.ForwardStep
import E8Action.LinkRate

/-!
# Light and the forward step

The massless fermion of `ForwardStep` goes `1/√3` of a hop for each tick. Light must keep up with it.

**The link rule does not.** `LinkRate.slow`: for each price `g < 1/2` light goes less than half a hop for each update. `link_falls_behind`: along an axis, at the same wave with less than `2π/3` for each hop, the fermion turns faster for each such `g`. In long waves they agree only at `g = 2/3`, and there a
field runs away (`LinkRate.top_runs`). So **the rule with a rate on each link and the forward step cannot be the light and the fermion of one world.**

**A pair does.** Take a carrier and an empty line, the place that a carrier has left. The pair has no charge.
* `empty_same_walk`: **the empty line takes the same step as the carrier**, if its record is read with `flip`. `flip` changes the two hands and turns the spin (`flip_changes_hand`). So an empty line of the left hand goes as a carrier of the right hand.
* `neutral_pair`: so the joint record goes to `U N Uᵀ`, with `U` the step at half of the momentum for each of the two.
* `pair_wave`: if both have the phase `z`, the pair has `z²`. This holds for any step. So light has the speed of the fermion because it is made of it, and nothing is set by hand.
* `pair_cone`: the exact light cone of the pair is `3 sin²(ω/4) = Σ sin²(kⱼ/4)`. In long waves it is that of the fermion, `1/√3` of a hop for each tick in all directions.

**Two waves go across.** The step along an axis keeps the spin about it (`spin_kept`), and for each sense of the spin there is a carrier that goes forward (`both_spins`). `half_turn`: a pair with two equal spins changes its sign after half a turn about its direction, so it is a transverse wave. There are two, one for each sense. A pair with two opposite spins does not change. Those are two more waves, and they are not light.

**The parts are not carriers of matter.** `heavy_parts`: let the two parts change hand, as every charged particle does. Then each wave of the pair stands still or has a phase of `2μ` or more, also in long waves. So there is no light. A hold does not help, because it gives the same law (`PairHold.held_one`).
So what stays is the law and not the parts: **light is one record with the law `N → U N Uᵀ`**, with `U` the step of one line that does not change hand. `ParticleAction.GaugeModes`: light lives on a link, and it is the direction that leaves the reference alone, the electric charge (`E8Constants.ReferenceDirections.fixes_iff`). The middle of the hold is the middle of a link of space. "Carrier" and "empty line" are names for the two sides of this record.

**The same for all generations.** The six ticks have the key of the spacetime roots, so they keep the label of a particle (`ParticleSubstrate.LineCount.root_zero_key`). A step by the root of a particle would not do: `ParticleAction.MassHop.packet_is_not_step`.

**Not derived.** That such a pair is the record on a link. That it is prepared. The rule that keeps the two together is in `PairHold`, and what the pair is on E8 in `E8Transitions.LightPair`. What sets the two waves with opposite spins apart from light.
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

/-! ## A carrier and an empty line -/

/-- The reading of an empty line: it changes the hand and turns the spin. -/
def flip : Spin := !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

theorem flip_unitary : flipᴴ * flip = 1 ∧ flip * flipᴴ = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [flip, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply])

theorem flip_changes_hand : flip * gamma = -(gamma * flip) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flip, gamma, Matrix.mul_apply, Fin.sum_univ_four]

/-- **An empty line takes the step of a carrier.** Its record is the conjugate, with the opposite momentum. -/
theorem empty_same_walk (k : Fin 3 → ℝ) : flip * (walk (-k)).map (starRingEnd ℂ) = walk k * flip := by
  have m : mean (-k) = mean k := by simp [mean]
  have a : tilt (-k) = tilt k := by simp [tilt]
  have b : tilt' (-k) = tilt' k := by simp [tilt']
  have c (j) : (starRingEnd ℂ) (Complex.sin (k j)) = Complex.sin (k j) := by rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, walk, turn, m, a, b, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  fin_cases i <;> fin_cases j <;> simp [flip, five, c] <;> ring

/-- **The neutral pair.** The carrier has the index on the left and the empty line that on the right. -/
theorem neutral_pair (k : Fin 3 → ℝ) (M : Spin) : (walk k * M * ((walk (-k)).map (starRingEnd ℂ))ᵀ) * flipᵀ = walk k * (M * flipᵀ) * (walk k)ᵀ := by
  rw [mul_assoc, ← transpose_mul, empty_same_walk, transpose_mul]
  simp only [mul_assoc]

/-- **A pair turns by both phases**, for any step. -/
theorem pair_wave {n : Type*} [Fintype n] (U : Matrix n n ℂ) {v u : n → ℂ} {z w : ℂ} (hv : U *ᵥ v = z • v) (hu : U *ᵥ u = w • u) : U * vecMulVec v u * Uᵀ = (z * w) • vecMulVec v u := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hv, hu, smul_vecMulVec, vecMulVec_smul, smul_smul]

/-! ## Across -/

/-- The spin about the third axis. -/
def spin : Spin := diagonal ![1, -1, 1, -1]

theorem spin_turn (t : ℝ) : spin * turn (Pi.single 2 t) = turn (Pi.single 2 t) * spin := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, turn, five, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The step along the axis keeps it. -/
theorem spin_kept (t : ℝ) : spin * walk (Pi.single 2 t) = walk (Pi.single 2 t) * spin := by
  simp only [walk, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, spin_turn]

/-- A carrier with the first part `e` and what the turn makes of it. -/
def runner (t : ℝ) (e : Fin 4 → ℂ) : Fin 4 → ℂ := turn (Pi.single 2 t) *ᵥ e + ((√(1 - mean (Pi.single 2 t) ^ 2) : ℝ) : ℂ) • e

theorem runner_goes (t : ℝ) (e : Fin 4 → ℂ) :
    walk (Pi.single 2 t) *ᵥ runner t e = ((mean (Pi.single 2 t) : ℂ) + Complex.I * ((√(1 - mean (Pi.single 2 t) ^ 2) : ℝ) : ℂ)) • runner t e := by
  set k : Fin 3 → ℝ := Pi.single 2 t
  have m : 0 ≤ 1 - mean k ^ 2 := by
    have a (j) := Real.neg_one_le_cos (k j)
    have b (j) := Real.cos_le_one (k j)
    have : |mean k| ≤ 1 := abs_le.2 ⟨by unfold mean; linarith [a 0, a 1, a 2], by unfold mean; linarith [b 0, b 1, b 2]⟩
    nlinarith [sq_abs (mean k), abs_nonneg (mean k)]
  have q : ((√(1 - mean k ^ 2) : ℝ) : ℂ) * ((√(1 - mean k ^ 2) : ℝ) : ℂ) = ((1 - mean k ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt m]
  have h : turn k *ᵥ runner t e = ((√(1 - mean k ^ 2) : ℝ) : ℂ) • runner t e := by
    change turn k *ᵥ (turn k *ᵥ e + _ • e) = _ • (turn k *ᵥ e + _ • e)
    rw [mulVec_add, mulVec_mulVec, turn_square, smul_mulVec, one_mulVec, mulVec_smul, smul_add, smul_smul, q, add_comm]
  rw [walk, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h, smul_smul, ← add_smul]

theorem runner_spin (t : ℝ) {e : Fin 4 → ℂ} {s : ℂ} (h : spin *ᵥ e = s • e) : spin *ᵥ runner t e = s • runner t e := by
  rw [runner, mulVec_add, mulVec_mulVec, spin_turn, ← mulVec_mulVec, h, mulVec_smul, mulVec_smul, h, smul_add, smul_comm s]

/-- **Both senses of the spin go forward** with the same phase. -/
theorem both_spins {t : ℝ} (h : 0 < Real.sin t) : (runner t ![1, 0, 0, 0] ≠ 0 ∧ spin *ᵥ runner t ![1, 0, 0, 0] = (1 : ℂ) • runner t ![1, 0, 0, 0]) ∧
    (runner t ![0, 0, 0, 1] ≠ 0 ∧ spin *ᵥ runner t ![0, 0, 0, 1] = (-1 : ℂ) • runner t ![0, 0, 0, 1]) := by
  have p : (0 : ℝ) < Real.sin t / √3 + √(1 - mean (Pi.single 2 t) ^ 2) := add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine ⟨⟨fun e => ?_, ?_⟩, ⟨fun e => ?_, ?_⟩⟩
  · have := congrFun e 0
    simp [runner, turn, five] at this
    exact p.ne' (by exact_mod_cast this)
  · exact runner_spin t (by ext i; fin_cases i <;> simp [spin, Matrix.mulVec_diagonal])
  · have := congrFun e 3
    simp [runner, turn, five] at this
    exact p.ne' (by exact_mod_cast this)
  · exact runner_spin t (by ext i; fin_cases i <;> simp [spin, Matrix.mulVec_diagonal])

/-- **Half a turn about the direction.** Equal spins `s = s'` change the sign of the pair: a wave across. Opposite spins do not: a wave along. -/
theorem half_turn {v u : Fin 4 → ℂ} {s s' : ℂ} (hv : spin *ᵥ v = s • v) (hu : spin *ᵥ u = s' • u) :
    (Complex.I • spin) * vecMulVec v u * (Complex.I • spin)ᵀ = (-(s * s')) • vecMulVec v u := by
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, pair_wave spin hv hu, smul_smul, neg_one_mul]

/-- **The light cone of the pair.** Each carrier has half of the momentum and half of the phase `ω`. -/
theorem pair_cone (k : Fin 3 → ℝ) (ω : ℝ) : Real.cos (ω / 2) = mean (fun j => k j / 2) ↔ 3 * Real.sin (ω / 4) ^ 2 = Real.sin (k 0 / 4) ^ 2 + Real.sin (k 1 / 4) ^ 2 + Real.sin (k 2 / 4) ^ 2 := by
  have := light_cone (fun j => k j / 2) (ω / 2)
  simp only [div_div] at this
  norm_num at this
  exact this

/-! ## Parts that change hand -/

/-- **Heavy parts make no light.** Let both parts have the step `ForwardStep.pair`, with the change of hand `μ`. Each wave of the two together has the phase zero at every momentum, so it does not move, or its phase is `2μ` or more. -/
theorem heavy_parts {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ Real.pi / 2) (k : Fin 3 → ℝ) {v u : Sites → ℂ} (hv : v ≠ 0) (hu : u ≠ 0) {ω ω' : ℝ}
    (e : pair μ k *ᵥ v = Complex.exp (-(Complex.I * ω)) • v) (e' : pair μ k *ᵥ u = Complex.exp (-(Complex.I * ω')) • u) :
    Real.cos (ω + ω') = 1 ∨ Real.cos (ω + ω') ≤ Real.cos (2 * μ) := by
  have a := ForwardStep.pair_wave μ k hv e
  have b := ForwardStep.pair_wave μ k hu e'
  have c0 : 0 ≤ Real.cos μ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1
  have m1 : mean k ≤ 1 := by unfold mean; linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1), Real.cos_le_one (k 2)]
  have m2 : -1 ≤ mean k := by unfold mean; linarith [Real.neg_one_le_cos (k 0), Real.neg_one_le_cos (k 1), Real.neg_one_le_cos (k 2)]
  have s : Real.sin ω' ^ 2 = Real.sin ω ^ 2 := by rw [Real.sin_sq, Real.sin_sq, a, b]
  have t := Real.sin_sq_add_cos_sq ω
  have q : Real.cos ω ^ 2 ≤ Real.cos μ ^ 2 := by
    rw [a, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  rw [Real.cos_add, Real.cos_two_mul, show Real.cos ω' = Real.cos ω by rw [a, b]]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 s with h | h <;> rw [h]
  · right; nlinarith
  · left; nlinarith

end E8Action.CarrierPair
