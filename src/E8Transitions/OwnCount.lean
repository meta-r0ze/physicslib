import E8Transitions.WhichHop

/-!
# The twelve, or all twenty-four?

`WhichHop` leaves two totals beside the twelve silent roots: all 24 roots of spacetime, where the clock reading of a part can be ahead of the tick or behind it, and forward and backward hops beside the tick, where the inner address changes. This module asks what the extra count is that they change.

**1. It is not the own clock of a record.** PM's clock counts updates (PM paper, Operational Clocks: successive updates serve as ticks, and systems of different rates have different counts). So the extra count would be an own clock if it ran slower for a record that moves.
* `forward_pairs`: the six forward hops and their ways back give the rate a dependence on `κ`, the wave number along the count, only by `cos κ`.
* `no_own_clock`: **so at `κ = 0` the mean of the extra count stands still, for each momentum in space.** A record that moves gains and loses nothing against the tick.
* Beside that, a record of the 24 takes one update at each tick, as all do. If its reading is not the number of ticks, the reading does not count its updates.

**2. It is one more direction to go.** `drifts`: for a record at rest in space the rate depends on `κ`, so parts with different `κ` move along the count at different speeds, up to `12 a` for each tick. Two records that come from one event drift apart in it.
* `other_address`: with forward hops a carrier goes out and comes back to the same place at another address, for the 24 and for the hops beside the tick.
* `place_is_all`: **with the twelve the place is the whole address.** A word of silent hops that comes back to its place comes back to its address.

**So:** if a hop changes the place and nothing else, E8 takes the twelve. If matter had the 24 it would live in four directions, and two records at one place would mostly not meet.

**What this rests on.** The reading that a hop changes nothing but the place. A wave with `κ = 0` exactly is spread evenly over the count, and it does not show the fourth direction by itself. For such waves the 24 and the twelve differ only in their rates, and this is how `ParticleSubstrate.WilsonRoots` reads them.

**What it costs.** The matter of the constants has forward and backward rates. With the twelve alone and the speed one the Wilson point is `3/√2` and not `1 + √2` (`twelve_point`), and matter is not round to the next order (`tools/which_hop.py`). No certified value is changed here.
-/

noncomputable section
namespace E8Transitions.OwnCount
open Finset
open E8Action.ClockAlignment (sliceRoots clockAxisRoots)
open E8Action.ClockRing (V clockReading)
open E8Substrate.Lattices (pairing)

/-! ## 1. The wave number along the count -/

/-- The odd part along the axis `j`: the forward hop and the way back, for both ways along the axis, at the price `a`. The silent hops give `x`, which has no part along the count. -/
def odd (a : ℝ) (x k : Fin 3 → ℝ) (κ : ℝ) (j : Fin 3) : ℝ := 2 * a * Real.sin (k j + κ) - 2 * a * Real.sin (-k j + κ) + x j

/-- The even part. The silent hops and the mass give `y`. -/
def even (a y : ℝ) (k : Fin 3 → ℝ) (κ : ℝ) : ℝ := y + ∑ j, (2 * a * (1 - Real.cos (k j + κ)) + 2 * a * (1 - Real.cos (-k j + κ)))

/-- The rate of a wave. -/
def rate (a y : ℝ) (x k : Fin 3 → ℝ) (κ : ℝ) : ℝ := Real.sqrt (∑ j, odd a x k κ j ^ 2 + even a y k κ ^ 2)

/-- **The two ways along an axis leave only the cosine of `κ`.** -/
theorem forward_pairs (a y : ℝ) (x k : Fin 3 → ℝ) (κ : ℝ) : (∀ j, odd a x k κ j = 4 * a * Real.sin (k j) * Real.cos κ + x j) ∧ even a y k κ = y + ∑ j, 4 * a * (1 - Real.cos (k j) * Real.cos κ) := by
  constructor
  · intro j; rw [odd, Real.sin_add, Real.sin_add, Real.sin_neg, Real.cos_neg]; ring
  · rw [even]; congr 1; refine sum_congr rfl fun j _ => ?_
    rw [Real.cos_add, Real.cos_add, Real.sin_neg, Real.cos_neg]; ring

theorem same_both_ways (a y : ℝ) (x k : Fin 3 → ℝ) (κ : ℝ) : rate a y x k (-κ) = rate a y x k κ := by
  have h (t : ℝ) := forward_pairs a y x k t
  simp only [rate, (h _).1, (h _).2, Real.cos_neg]

/-- **The extra count is no own clock.** At `κ = 0` the rate does not change with `κ`, so the mean of the count stands still beside the tick, however the record moves in space. -/
theorem no_own_clock {a y : ℝ} {x k : Fin 3 → ℝ} (live : 0 < rate a y x k 0) : HasDerivAt (rate a y x k) 0 0 := by
  have d : DifferentiableAt ℝ (rate a y x k) 0 := by
    have ne : (∑ j, odd a x k 0 j ^ 2 + even a y k 0 ^ 2) ≠ 0 := fun h => by simp [rate, h] at live
    refine DifferentiableAt.sqrt ?_ ne
    unfold odd even; fun_prop
  have e : (fun t => rate a y x k (-t)) = rate a y x k := funext fun t => same_both_ways a y x k t
  have n : HasDerivAt (fun t => rate a y x k (-t)) (-deriv (rate a y x k) 0) 0 := by
    have := (show HasDerivAt (rate a y x k) (deriv (rate a y x k) 0) (-0) by simpa using d.hasDerivAt).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  rw [e] at n
  have := n.unique d.hasDerivAt
  have z : deriv (rate a y x k) 0 = 0 := by linarith
  simpa [z] using d.hasDerivAt

/-- **At rest in space a record still moves along the count**: at the speed `12 a sin κ`. -/
theorem drifts {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (κ : ℝ) : HasDerivAt (rate a m 0 0) (12 * a * Real.sin κ) κ := by
  have f : rate a m 0 0 = fun t => m + 12 * a * (1 - Real.cos t) := by
    funext t
    have p : 0 ≤ m + 12 * a * (1 - Real.cos t) := by nlinarith [Real.cos_le_one t, mul_nonneg ha (sub_nonneg.2 (Real.cos_le_one t))]
    obtain ⟨o, e⟩ := forward_pairs a m 0 0 t
    simp only [rate, o, e, Pi.zero_apply, Real.sin_zero, Real.cos_zero, sum_const, card_univ, Fintype.card_fin]
    rw [show (3 • (4 * a * 0 * Real.cos t + 0) ^ 2 + (m + 3 • (4 * a * (1 - 1 * Real.cos t))) ^ 2 : ℝ) = (m + 12 * a * (1 - Real.cos t)) ^ 2 by simp only [nsmul_eq_mul]; push_cast; ring, Real.sqrt_sq p]
  rw [f]
  refine ((((Real.hasDerivAt_cos κ).const_sub 1).const_mul (12 * a)).const_add m).congr_deriv ?_
  ring

/-! ## 2. Out and back -/

/-- **With forward hops a carrier comes back to its place at another address**, for the roots of spacetime and for the hops beside the tick. -/
theorem other_address : (∀ r ∈ clockAxisRoots, ∃ s ∈ clockAxisRoots, (∀ i, Space.place (r + s) i = 0) ∧ r + s ≠ 0) ∧
    ∀ d ∈ MixedStep.besides, ∃ e ∈ MixedStep.besides, (∀ i, Space.place (d + e) i = 0) ∧ d + e ≠ 0 := by decide +kernel

/-- Three silent hops that make all twelve. -/
def base : Fin 3 → V := ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![2, 3, 4, 6, 5, 4, 2, 1]]

/-- Each silent hop is a whole sum of the three. -/
theorem base_makes : (∀ i, base i ∈ sliceRoots) ∧ ∀ r ∈ sliceRoots, ∃ c : Fin 3 → Fin 3, r = ∑ i, ((c i : ℤ) - 1) • base i := by decide +kernel

theorem place_sum (c : Fin 3 → ℤ) (i : Fin 3) : Space.place (∑ j, c j • base j) i = ∑ j, c j * Space.place (base j) i := by
  simp only [Space.place, pairing, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_assoc]

/-- **With the twelve the place is the whole address**: a word of silent hops that comes back to its place is no word at all. -/
theorem place_is_all (c : Fin 3 → ℤ) (back : ∀ i, Space.place (∑ j, c j • base j) i = 0) : ∑ j, c j • base j = 0 := by
  have h0 := back 0; have h1 := back 1; have h2 := back 2
  rw [place_sum, Fin.sum_univ_three] at h0 h1 h2
  have n00 : Space.place (base 0) 0 = 0 := by decide +kernel
  have n01 : Space.place (base 0) 1 = 2 := by decide +kernel
  have n02 : Space.place (base 0) 2 = -2 := by decide +kernel
  have n10 : Space.place (base 1) 0 = 2 := by decide +kernel
  have n11 : Space.place (base 1) 1 = -2 := by decide +kernel
  have n12 : Space.place (base 1) 2 = 0 := by decide +kernel
  have n20 : Space.place (base 2) 0 = 0 := by decide +kernel
  have n21 : Space.place (base 2) 1 = 2 := by decide +kernel
  have n22 : Space.place (base 2) 2 = 2 := by decide +kernel
  rw [n00, n10, n20] at h0
  rw [n01, n11, n21] at h1
  rw [n02, n12, n22] at h2
  have c0 : c 0 = 0 := by omega
  have c1 : c 1 = 0 := by omega
  have c2 : c 2 = 0 := by omega
  simp [Fin.sum_univ_three, c0, c1, c2]

/-! ## 3. What the constants would see -/

/-- **The Wilson point of the twelve alone at the speed one** is `3/√2`. The speed is `4√2 b` and the point `12 b` for the price `b` of a silent hop. -/
theorem twelve_point {b : ℝ} (speed : 4 * Real.sqrt 2 * b = 1) : 12 * b = 3 / Real.sqrt 2 := by
  have s : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  field_simp; linarith

end E8Transitions.OwnCount
