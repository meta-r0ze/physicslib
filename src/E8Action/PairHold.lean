import E8Action.CarrierPair

/-!
# What keeps light together

`CarrierPair`: light is a carrier and an empty line, each with the step of `ForwardStep`. If each goes its own way, the two part. What is a rule that keeps them together?

**A hold.** After a tick the two are at an offset. A hold puts both back to their middle. It may give each offset a weight, and it asks for nothing but what the offset costs. On E8 there are three costs (`E8Transitions.LightPair.pair_is_link`): nothing for equal ticks, one minimum for ticks at a right angle, two for opposite ticks. So a hold has three free numbers.

**All three are fixed.** `hold_unique`: a hold that loses nothing has equal weights, up to one common phase. `hold_keeps`: with equal weights it loses nothing, at each wave. So the hold has no free number, and it has no part that can be left out: also opposite ticks count.

**It does not change light.** `held_one`: the pair with this hold goes to `U M Uᵀ`, the law of `CarrierPair.neutral_pair`. So all results of `CarrierPair` hold for it: the speed `1/√3` of a hop for each tick, and two waves across.

**It does not matter when the hold acts.** `total_free`: take two that go each its own way, for any step, and add up all pairs with one middle. This sum has a law of its own, and it is that of the hold. `any_time`: so a hold at each tick, or one hold after many ticks, give the same.

**Governor.** With the hold no offset is carried over, and the size stays the same at each tick. So nothing grows.

**Is a hold needed?** The sum over the offsets goes as light also with no hold. But then a reader has to add up places that are ever further apart. For a pair that starts at one place the chance that both are at one place falls faster than `1/t²` (numerical, `tools/pair_parting.py`). For a reader at one place this comes on top of the thinning of light with the distance.

**What the parts are.** Not carriers of matter: those change hand, and then no hold gives light (`CarrierPair.heavy_parts`). The hold is the law of one record on a link, and the middle is its place.

**Premises.** That light is held: a record of the offset is not kept. That the weight depends only on the cost of the offset.
**Not derived.** What in the machine does the hold. The middle of two ticks at a right angle is the middle of a link of space, and not a place.
-/

noncomputable section
open Matrix
namespace E8Action.PairHold
open ConcreteFermion ForwardStep

/-- An axis and a sense. -/
abbrev Tick := Fin 3 × Bool

/-- The part of the step for one tick, with the phase of the wave. -/
def leg (k : Fin 3 → ℝ) (a : Tick) : Spin :=
  if a.2 then Complex.exp (Complex.I * k a.1) • ((2 : ℂ)⁻¹ • forward a.1) else Complex.exp (-(Complex.I * k a.1)) • ((2 : ℂ)⁻¹ • back a.1)

theorem legs (k : Fin 3 → ℝ) : ∑ a, leg k a = walk k := by
  rw [walk_is_six, six, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by simp [leg]

/-- `x` for equal ticks, `y` for ticks at a right angle, `z` for opposite ticks. -/
def weight (x y z : ℂ) (a b : Tick) : ℂ := if a.1 = b.1 then (if a.2 = b.2 then x else z) else y

/-- One tick of a pair that is put back to its middle, on the wave with the half momentum `k`. -/
def held (w : Tick → Tick → ℂ) (k : Fin 3 → ℝ) (M : Spin) : Spin := ∑ a, ∑ b, w a b • (leg k a * M * (leg k b)ᵀ)

/-- The sum of the squares of all entries. -/
def size (M : Spin) : ℂ := ∑ i, ∑ j, M i j * star (M i j)

def p : ℂ := (√2 : ℂ)⁻¹
def q : ℂ := (√3 : ℂ)⁻¹
theorem p2 : p ^ 2 = 1 / 2 := by
  have : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [p, inv_pow, this]; norm_num
theorem q2 : q ^ 2 = 1 / 3 := by
  have : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [q, inv_pow, this]; norm_num
theorem I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
theorem I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
theorem quarter : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
theorem quarter' : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by rw [Complex.exp_neg, quarter, Complex.inv_I]

/-- `s` is the sense on the axis. -/
def part2 (s : ℂ) (j : Fin 3) : Spin :=
  let g : ℂ := Complex.I * p * (![2, -1, -1] : Fin 3 → ℂ) j / 6
  let h : ℂ := p * q * (![0, 1, -1] : Fin 3 → ℂ) j / 2
  let a : Fin 3 → ℂ := fun i => if i = j then s * q / 2 else 0
  !![1 / 6 + a 2, a 0 - Complex.I * a 1, g + h, 0; a 0 + Complex.I * a 1, 1 / 6 - a 2, 0, g + h; g - h, 0, 1 / 6 - a 2, -a 0 + Complex.I * a 1; 0, g - h, -a 0 - Complex.I * a 1, 1 / 6 + a 2]

theorem forward_part (j : Fin 3) : (2 : ℂ)⁻¹ • forward j = part2 1 j := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [forward, part2, side, alpha, beta, gamma, p, q] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem back_part (j : Fin 3) : (2 : ℂ)⁻¹ • back j = part2 (-1) j := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [back, part2, side, alpha, beta, gamma, p, q] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem held_single (w : Tick → Tick → ℂ) (k : Fin 3 → ℝ) (s t i j : Fin 4) : held w k (single s t 1) i j = ∑ a, ∑ b, w a b * (leg k a i s * leg k b j t) := by
  simp only [held, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- Two waves that the proof of `hold_unique` uses. -/
def flat : Fin 3 → ℝ := ![Real.pi / 2, Real.pi / 2, 0]
def edge : Fin 3 → ℝ := ![0, Real.pi / 2, 0]

macro "entries" : tactic => `(tactic| (
  ext i j
  rw [held_single]
  simp only [leg, forward_part, back_part]
  fin_cases i <;> fin_cases j <;>
  simp [weight, flat, edge, quarter, quarter', -Complex.ofReal_div, Fintype.sum_prod_type, Fin.sum_univ_three, part2] <;>
  ring_nf <;> simp only [p2, q2, I3, I4, Complex.I_sq] <;> ring_nf))

variable (x y z : ℂ)
/-! ### Five states that fix the weights -/

set_option maxHeartbeats 2000000 in
theorem c1 : held (weight x y z) 0 (single 0 0 1) = !![(x + 2 * y) / 3, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by entries
set_option maxHeartbeats 2000000 in
theorem c2 : held (weight x y z) flat (single 0 0 1) = !![x / 9, y * q * (-1 + Complex.I) / 3, x * p * (q / 3 - Complex.I / 9), 0;
    y * q * (-1 + Complex.I) / 3, -(2 * Complex.I * y) / 3, y * p * ((q - 1) + Complex.I * (1 + q)) / 3, 0;
    x * p * (q / 3 - Complex.I / 9), y * p * ((q - 1) + Complex.I * (1 + q)) / 3, x * (1 / 9 - Complex.I * q / 3), 0; 0, 0, 0, 0] := by entries
set_option maxHeartbeats 2000000 in
theorem c3 : held (weight x y z) edge (single 0 0 1) = !![2 * (x + y) / 9, -(2 * q * y) / 3, (x + y) * p * (q / 3 + Complex.I / 9), 0;
    -(2 * q * y) / 3, x / 3, -(y * p * (1 + Complex.I * q)) / 3, 0;
    (x + y) * p * (q / 3 + Complex.I / 9), -(y * p * (1 + Complex.I * q)) / 3, x * (-1 / 9 - Complex.I * q / 3) + y * (2 / 9 + 2 * Complex.I * q / 3), 0; 0, 0, 0, 0] := by entries
set_option maxHeartbeats 2000000 in
theorem c4 : held (weight x y z) (fun _ => Real.pi / 2) (single 0 3 1) = !![0, 0, y * (1 - Complex.I) / 3, -x / 3; 0, 0, (x + z) / 3, -(y * (1 + Complex.I)) / 3; 0, (x - z) / 3, 0, 0; 0, 0, 0, 0] := by entries
set_option maxHeartbeats 2000000 in
theorem c5 : held (weight x y z) (fun _ => Real.pi / 2) (single 0 1 1) = !![y * (-1 + Complex.I) / 3, z / 3, 0, 0; -(x + z) / 3, y * (1 + Complex.I) / 3, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by entries

theorem conj_p : (starRingEnd ℂ) p = p := by simp [p, Complex.conj_ofReal]
theorem conj_q : (starRingEnd ℂ) q = q := by simp [q, Complex.conj_ofReal]
theorem size_single (s t : Fin 4) : size (single s t 1) = 1 := by
  simp [size, Matrix.single_apply, ite_and]

/-- **Only equal weights lose nothing.** -/
theorem hold_unique (h : ∀ k M, size (held (weight x y z) k M) = size M) : y = x ∧ z = x ∧ x * star x = 1 := by
  have e1 := h 0 (single 0 0 1)
  have e2 := h flat (single 0 0 1)
  have e3 := h edge (single 0 0 1)
  have e4 := h (fun _ => Real.pi / 2) (single 0 3 1)
  have e5 := h (fun _ => Real.pi / 2) (single 0 1 1)
  rw [size_single] at e1 e2 e3 e4 e5
  rw [c1] at e1
  rw [c2] at e2
  rw [c3] at e3
  rw [c4] at e4
  rw [c5] at e5
  simp [size, Fin.sum_univ_four, conj_p, conj_q, Complex.conj_ofNat] at e1 e2 e3 e4 e5
  ring_nf at e1 e2 e3 e4 e5
  simp only [p2, q2, Complex.I_sq] at e1 e2 e3 e4 e5
  have X : x * (starRingEnd ℂ) x = 1 := by linear_combination (-5) * e2 + 6 * e3
  have Y : y * (starRingEnd ℂ) y = 1 := by linear_combination (9 / 8) * e2 - (1 / 8) * X
  have xy : (x - y) * (starRingEnd ℂ) (x - y) = 0 := by rw [map_sub]; linear_combination (-9 / 2) * e1 + (3 / 2) * X + 3 * Y
  have Z : z * (starRingEnd ℂ) z = 1 := by linear_combination (9 / 2) * e4 - (3 / 2) * X - 2 * Y
  have xz : (x - z) * (starRingEnd ℂ) (x - z) = 0 := by rw [map_sub]; linear_combination (-9) * e5 + 2 * X + 4 * Y + 3 * Z
  rw [Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero, sub_eq_zero] at xy xz
  exact ⟨xy.symm, xz.symm, X⟩

/-! ## The hold with equal weights -/

/-- **The hold gives the law of the neutral pair.** -/
theorem held_one (k : Fin 3 → ℝ) (M : Spin) : held (fun _ _ => 1) k M = walk k * M * (walk k)ᵀ := by
  simp only [held, one_smul, ← legs, transpose_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem size_trace (M : Spin) : size M = (M * Mᴴ).trace := by simp [size, Matrix.trace, Matrix.mul_apply, conjTranspose_apply]

/-- **It loses nothing**, at each wave. -/
theorem hold_keeps (k : Fin 3 → ℝ) (M : Spin) : size (held (fun _ _ => 1) k M) = size M := by
  have u : (walk k)ᵀ * (walk k)ᵀᴴ = 1 := by
    rw [show (walk k)ᵀᴴ = ((walk k)ᴴ)ᵀ from rfl, ← transpose_mul, walk_unitary, transpose_one]
  rw [held_one, size_trace, size_trace, conjTranspose_mul, conjTranspose_mul]
  rw [show walk k * M * (walk k)ᵀ * ((walk k)ᵀᴴ * (Mᴴ * (walk k)ᴴ)) = walk k * M * ((walk k)ᵀ * (walk k)ᵀᴴ) * (Mᴴ * (walk k)ᴴ) by simp only [mul_assoc]]
  rw [u, mul_one, trace_mul_comm, mul_assoc, ← mul_assoc _ (walk k), walk_unitary, one_mul, trace_mul_comm]

/-! ## The reading that does not ask for the offset -/

section free
variable {ι X n : Type*} [Fintype ι] [Fintype X] [AddCommGroup X] [Fintype n]

/-- One tick of a pair whose two members go each its own way. `d a` is the step of the tick `a`. -/
def free (A : ι → Matrix n n ℂ) (d : ι → X) (Ψ : X → X → Matrix n n ℂ) (x y : X) : Matrix n n ℂ := ∑ a, ∑ b, A a * Ψ (x - d a) (y - d b) * (A b)ᵀ

/-- One tick of a pair that is put back to its middle. `c` is twice the middle. -/
def middle (A : ι → Matrix n n ℂ) (d : ι → X) (N : X → Matrix n n ℂ) (c : X) : Matrix n n ℂ := ∑ a, ∑ b, A a * N (c - (d a + d b)) * (A b)ᵀ

/-- The sum over all pairs with one middle, whatever their offset. -/
def total (Ψ : X → X → Matrix n n ℂ) (c : X) : Matrix n n ℂ := ∑ x, Ψ x (c - x)

/-- **The sum over the offsets has its own law**, and it is that of the hold. -/
theorem total_free (A : ι → Matrix n n ℂ) (d : ι → X) (Ψ : X → X → Matrix n n ℂ) : total (free A d Ψ) = middle A d (total Ψ) := by
  funext c
  simp only [total, free, middle, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (d a))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 3
  abel

/-- **When it is held does not matter.** Any number of free ticks and then one hold gives the same as a hold at each tick. -/
theorem any_time (A : ι → Matrix n n ℂ) (d : ι → X) (Ψ : X → X → Matrix n n ℂ) (t : ℕ) : total ((free A d)^[t] Ψ) = (middle A d)^[t] (total Ψ) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', total_free, ih]
end free

end E8Action.PairHold
