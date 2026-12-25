import E8Action.CarrierStatistics
import E8Action.PairHold

/-!
# How much light fits in one wave

`CarrierPair`: light is a carrier and an empty line. Two carriers never share a slot (`CarrierStatistics.exclusion`), and so with two empty lines. But light has to share one wave. Can it?

**A pair on one slot.** Let `a` make a carrier and `h` an empty line on the same slot. Each two of these makers change the sign when they are exchanged.
* `pair_square`: two pairs on one slot are nothing.
* `pair_commutes`: the order of two pairs does not matter. **So pairs have no sign of exchange.** They are alike in the way light must be, up to the limit of one for each slot.

**With no hold only one fits.** `product_square`: if the carrier has a wave of its own and the empty line has a wave of its own, the pair is a product, and two of them in one wave are nothing. So light from two free waves is ruled out.

**With the hold many fit.** The hold (`PairHold`) keeps the two on one slot, and the wave is a sum over the slots.
* `wave_power`: `n` pairs in one wave are a sum over all sets of `n` slots, each `n!` times.
* `fit`: the size of this, against the size `n!` that `n` free records in one wave would have. It is the chance that `n` picks of a slot are all different.
* `fit_even`: for a wave spread evenly over `M` slots it is `M (M − 1) ⋯ (M − n + 1) / Mⁿ`.
* `fit_next`: so the next one comes in with the factor `(n + 1)(1 − n/M)`. The part `n + 1` is that of light: what is there draws more in. The part `1 − n/M` is the room that is left.
* `fit_lower`: the loss is less than `n (n − 1)/(2 M)`. `fit_full`: more than `M` do not fit.

**So light can share a wave, and the number of slots is the limit.** For a wave over a large region the limit is far away.

| Pair | Slots | In one wave |
| --- | --- | --- |
| Two free waves | 1 | One |
| Held, over `M` slots | `M` | Up to `M`, as light while `n² ≪ M` for the state, and `n ≪ M` for the next one |

**Not derived.** What a slot is for light: a place, or a place and an internal label. What two pairs do that come to one slot: `PairHold` is the rule for one pair. If a field that does not change in time is made of pairs. It would need slow waves with very many pairs, and this has a limit.
-/

noncomputable section
namespace E8Action.SharedWave
open Finset

/-! ## Pairs on slots -/

section makers
variable {R : Type*} [Ring R]

/-- **Two pairs on one slot are nothing.** -/
theorem pair_square {a h : R} (aa : a * a = 0) (ha : h * a = -(a * h)) : a * h * (a * h) = 0 := by
  rw [mul_assoc, ← mul_assoc h, ha, neg_mul, mul_neg, mul_assoc, ← mul_assoc a a, aa, zero_mul, neg_zero]

/-- **Pairs have no sign of exchange.** -/
theorem pair_commutes {a h b g : R} (ab : a * b = -(b * a)) (ag : a * g = -(g * a)) (hb : h * b = -(b * h)) (hg : h * g = -(g * h)) : a * h * (b * g) = b * g * (a * h) := by
  calc a * h * (b * g) = a * (h * b) * g := by noncomm_ring
    _ = -(a * b * (h * g)) := by rw [hb]; noncomm_ring
    _ = -(b * (a * g) * h) := by rw [ab, hg]; noncomm_ring
    _ = b * g * (a * h) := by rw [ag]; noncomm_ring

end makers

/-- **Two free waves hold one pair.** `A` is the wave of the carrier and `H` that of the empty line, each a sum over all slots with its own weights. -/
theorem product_square {R X : Type*} [Ring R] [Algebra ℂ R] [Fintype X] {a h : X → R} (u v : X → ℂ) (aa : ∀ s t, a s * a t = -(a t * a s)) (ha : ∀ s t, h s * a t = -(a t * h s)) :
    ((∑ s, u s • a s) * ∑ s, v s • h s) * ((∑ s, u s • a s) * ∑ s, v s • h s) = 0 := by
  have two : ∀ x : R, x = -x → x = 0 := fun x e => by
    have : (2 : ℂ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel x
    simpa using this
  refine pair_square (two _ ?_) ?_
  · conv_lhs => rw [sum_mul_sum, sum_comm]
    rw [sum_mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm, aa t s, smul_neg, mul_comm]
  · rw [sum_mul_sum, sum_mul_sum, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm, ha t s, smul_neg, mul_comm]

/-! ## Many pairs in one wave -/

/-- **`n` pairs in one wave** go to `n` different slots, in each order. `x s` is the pair on the slot `s`, with its weight. -/
theorem wave_power {R X : Type*} [CommRing R] [DecidableEq X] (x : X → R) (sq : ∀ s, x s * x s = 0) (S : Finset X) (n : ℕ) :
    (∑ s ∈ S, x s) ^ n = n.factorial • ∑ T ∈ S.powersetCard n, ∏ s ∈ T, x s := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert a S ha ih =>
    cases n with
    | zero => simp
    | succ n =>
      have p (y : R) : (x a + y) ^ (n + 1) = y ^ (n + 1) + (n + 1 : ℕ) * (x a * y ^ n) := by
        induction n with
        | zero => simp; ring
        | succ n ih => rw [pow_succ, ih]; push_cast; linear_combination ((n : R) + 1) * y ^ n * sq a
      rw [sum_insert ha, p, ih, ih, powersetCard_succ_insert ha, sum_union, sum_image, smul_add, Nat.factorial_succ]
      · congr 1
        rw [show ∑ T ∈ S.powersetCard n, ∏ s ∈ insert a T, x s = x a * ∑ T ∈ S.powersetCard n, ∏ s ∈ T, x s by
          rw [mul_sum]; exact sum_congr rfl fun T hT => prod_insert fun h => ha ((mem_powersetCard.1 hT).1 h)]
        simp only [nsmul_eq_mul]; push_cast; ring
      · intro T hT U hU e
        have t : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
        have u : a ∉ U := fun h => ha ((mem_powersetCard.1 hU).1 h)
        rw [← erase_insert t, e, erase_insert u]
      · rw [disjoint_left]
        intro T hT hT'
        obtain ⟨U, -, rfl⟩ := mem_image.1 hT'
        exact ha ((mem_powersetCard.1 hT).1 (mem_insert_self a U))

/-- How well `n` pairs fit. `p s` is the chance of the slot `s` in the wave. The size of `wave_power` is `(n!)²` times the sum, and `n` free records would have `n!`. -/
def fit {X : Type*} [Fintype X] (p : X → ℝ) (n : ℕ) : ℝ := n.factorial * ∑ T ∈ (univ : Finset X).powersetCard n, ∏ s ∈ T, p s

variable {X : Type*} [Fintype X]

theorem fit_even (n : ℕ) : fit (fun _ : X => (Fintype.card X : ℝ)⁻¹) n = (Fintype.card X).descFactorial n / (Fintype.card X : ℝ) ^ n := by
  rw [fit, sum_congr rfl fun T hT => by rw [prod_const, (mem_powersetCard.1 hT).2], sum_const, card_powersetCard, card_univ, nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; rw [inv_pow]; ring

/-- **The next one.** -/
theorem fit_next [Nonempty X] (n : ℕ) (hn : n ≤ Fintype.card X) : fit (fun _ : X => (Fintype.card X : ℝ)⁻¹) (n + 1) = fit (fun _ : X => (Fintype.card X : ℝ)⁻¹) n * (1 - n / Fintype.card X) := by
  have c : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fit_even, fit_even, Nat.descFactorial_succ, pow_succ]
  push_cast [Nat.cast_sub hn]; field_simp

theorem fit_full {n : ℕ} (hn : Fintype.card X < n) (p : X → ℝ) : fit p n = 0 := by
  rw [fit, powersetCard_eq_empty.2 (by rwa [card_univ]), sum_empty, mul_zero]

/-- **The loss is small** while `n²` is small against the number of slots. -/
theorem fit_lower [Nonempty X] (n : ℕ) (hn : n ≤ Fintype.card X) : 1 - n * (n - 1) / (2 * Fintype.card X) ≤ fit (fun _ : X => (Fintype.card X : ℝ)⁻¹) n ∧ fit (fun _ : X => (Fintype.card X : ℝ)⁻¹) n ≤ 1 := by
  have c : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have z (n : ℕ) : 0 ≤ fit (fun _ : X => (Fintype.card X : ℝ)⁻¹) n := by rw [fit_even]; positivity
  induction n with
  | zero => simp [fit]
  | succ n ih =>
    obtain ⟨l, u⟩ := ih (by omega)
    have m : (n : ℝ) / Fintype.card X ≤ 1 := by rw [div_le_one c]; exact_mod_cast (by omega : n ≤ Fintype.card X)
    have m0 : 0 ≤ (n : ℝ) / Fintype.card X := by positivity
    rw [fit_next n (by omega)]
    have e : 1 - ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / (2 * Fintype.card X) = 1 - n * (n - 1) / (2 * Fintype.card X) - n / Fintype.card X := by push_cast; field_simp; ring
    rw [e]
    constructor <;> nlinarith [z n]

end E8Action.SharedWave
