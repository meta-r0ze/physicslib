import E8Action.CarrierStatistics
import E8Action.PairHold

/-!
# How much light fits in one wave

`CarrierPair`: light is a carrier and an empty line. Two carriers never share a slot (`CarrierStatistics.exclusion`), and so with two empty lines. But light has to share one wave. Can it?

**What this rests on.** The two parts are taken as carriers that never share a slot. They can not be carriers of matter (`CarrierPair.heavy_parts`). So read this module as: **if** the two sides of a record of light exclude each other, the limits below hold. If light is a record of its own on a link, with no parts, nothing here limits how much of it shares a wave.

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

**Two pairs that meet.** Take two slots and a rule that keeps the number of pairs. If both slots are full, all that the rule can do is to give a phase.
* `phase_fixed`: this phase has no free value. If a wave goes with `z` and two pairs share it, the phase is `z²`.
* `pass_or_trade`: **light shares every wave exactly only if two slots pass or trade.** Each other rule disturbs some shared wave.
* `trade_keeps`, `fit_trade`: with trades it is exact for any number of pairs and any number of slots.
* On each diagonal of space the step of `ForwardStep` is a pure shift (`ForwardStep.diagonal_shift`). In other directions it spreads one pair over more slots. So there light that is dense acts on light, and the effect goes away as the share `n/M` of full slots goes to zero.
* To hold each pair by itself is not enough. Where two come to one slot a part is lost (numerical, `tools/pair_meeting.py`: up to `0.9 %` in a tick for two that start side by side).

**Not derived.** What a slot is for light: a place, or a place and an internal label. The rule on E8 that spreads one pair as `PairHold` says and passes or trades where two meet, and how strong light then acts on light. That a rule is made of steps on two slots is a premise here. If a field that does not change in time is made of pairs. It would need slow waves with very many pairs, and this has a limit.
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

/-! ## Two pairs that meet

A rule for two slots that keeps the number of pairs. `G` is what it does to one pair. If both slots are full there is only one state, so it can give this state a phase `φ` and nothing else. -/

/-- Two pairs in the wave `w`: the part with both slots full (`wave_power`). -/
def both (w : Fin 2 → ℂ) : ℂ := 2 * (w 0 * w 1)

theorem both_is_square {R : Type*} [CommRing R] [Algebra ℂ R] {x y : R} (hx : x * x = 0) (hy : y * y = 0) (w : Fin 2 → ℂ) : (w 0 • x + w 1 • y) ^ 2 = both w • (x * y) := by
  simp only [both, Algebra.smul_def, map_mul, map_ofNat]
  linear_combination (algebraMap ℂ R (w 0)) ^ 2 * hx + (algebraMap ℂ R (w 1)) ^ 2 * hy

/-- **One wave fixes the phase.** If a wave over both slots goes with `z` and two pairs share it, then `φ = z²`. -/
theorem phase_fixed {G : Matrix (Fin 2) (Fin 2) ℂ} {φ z : ℂ} {w : Fin 2 → ℂ} (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (e : G.mulVec w = z • w) (h : both (G.mulVec w) = φ * both w) : φ = z ^ 2 := by
  rw [e] at h
  simp only [both, Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero h0 h1)) (by linear_combination -h)

/-- **Two waves make it a reflection**, up to the phase. -/
theorem two_waves {G : Matrix (Fin 2) (Fin 2) ℂ} {φ z z' : ℂ} {w w' : Fin 2 → ℂ} (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h0' : w' 0 ≠ 0) (h1' : w' 1 ≠ 0) (e : G.mulVec w = z • w) (e' : G.mulVec w' = z' • w')
    (h : ∀ w, both (G.mulVec w) = φ * both w) : z' = z ∨ z' = -z :=
  sq_eq_sq_iff_eq_or_eq_neg.1 ((phase_fixed h0' h1' e' (h w')).symm.trans (phase_fixed h0 h1 e (h w)))

/-- **Pass or trade.** A rule that loses nothing lets two pairs share each wave exactly if it leaves each slot as it is or exchanges the two, up to phases. -/
theorem pass_or_trade {G : Matrix (Fin 2) (Fin 2) ℂ} (u : G.conjTranspose * G = 1) : (∃ φ : ℂ, ∀ w, both (G.mulVec w) = φ * both w) ↔ (G 0 1 = 0 ∧ G 1 0 = 0) ∨ (G 0 0 = 0 ∧ G 1 1 = 0) := by
  have u0 := congrFun (congrFun u 0) 0
  have u1 := congrFun (congrFun u 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at u0 u1
  constructor
  · rintro ⟨φ, h⟩
    have a := h ![1, 0]
    have b := h ![0, 1]
    simp [both, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b
    rcases a with a | a <;> rcases b with b | b
    · have := congrFun (congrFun u 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, a, b] at this
      rcases this with t | t <;> simp [t, a, b] at u0 u1
    · exact .inr ⟨a, b⟩
    · exact .inl ⟨b, a⟩
    · have := congrFun (congrFun u 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, a, b] at this
      rcases this with t | t <;> simp [t, a, b] at u0 u1
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨G 0 0 * G 1 1, fun w => by simp [both, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]; ring⟩
    · exact ⟨G 0 1 * G 1 0, fun w => by simp [both, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]; ring⟩

omit [Fintype X] in
/-- **A trade of any slots keeps each shared wave**, for any number of pairs. `σ` says where each slot goes, `c` gives the phases, `w'` is the wave after the trade. -/
theorem trade_keeps [DecidableEq X] (σ : Equiv.Perm X) (c w w' : X → ℂ) (h : ∀ s, w' (σ s) = c s * w s) (T : Finset X) : ∏ s ∈ T.map σ.toEmbedding, w' s = (∏ s ∈ T, c s) * ∏ s ∈ T, w s := by
  rw [prod_map, ← prod_mul_distrib]
  exact prod_congr rfl fun s _ => h s

theorem fit_trade [DecidableEq X] (σ : Equiv.Perm X) (p : X → ℝ) (n : ℕ) : fit (fun s => p (σ s)) n = fit p n := by
  rw [fit, fit]
  congr 1
  have e : (univ : Finset X).powersetCard n = ((univ : Finset X).powersetCard n).map (mapEmbedding σ.toEmbedding).toEmbedding := by
    rw [← powersetCard_map, map_univ_equiv]
  conv_rhs => rw [e, sum_map]
  refine sum_congr rfl fun T _ => ?_
  simp [mapEmbedding_apply, prod_map]

end E8Action.SharedWave
