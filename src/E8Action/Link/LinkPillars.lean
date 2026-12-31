import E8Action.Link.LinkWorld

/-!
# The six pillars of a link, in one pulse

This module is the place to see if the link system is done. The system is that of `LinkWorld` and `OnePulse`: a charge at each place, a whole number `n` on each link, and one pulse of one total `H = W + M` for each tick. `W` is the price of the numbers and `M` is all else (hops, turns, rounds).

| Pillar | For a link | Status | Where |
| --- | --- | --- | --- |
| Protocol | The law of Gauss holds at each place after each tick, to all orders | Proved. A hop that does not write its link breaks it | `LinkWorld.pulse_law`, `must_write` |
| Map | The number `n`. Its partner is an angle, so it is whole. The two ends read `n` and `−n` | Proved. It asks for no slot of its own: it is how the value of the link winds (`PriceFromReading.as_many`) | `LinkWorld.move_keeps`, `ends_read` |
| Margin | Two messages differ by one unit, and a hop writes one unit | Proved | `one_apart`, `hop_writes` |
| Toll | `n` units cost `q n²/2`, so each number but zero costs `q/2` at least | **Made by the reading of the triangles** (`PriceFromReading.toll`). `q n²/2` is its form for a weak flux (`CoupledStep.price`) | `least_toll` |
| Governor | Nothing is lost, and the price of all numbers never changes by more than `2B`, with `B` the bound of `M` | Proved, for finitely many states | `OnePulse.pulse_unitary`, `field_refuses` |
| Capacity | **Large numbers are rare at all times.** The chance of a number of `N` or more on a link is at most `2 (w + 2B)/(q N²)`, with `w` the price at the start | Proved from Toll and Governor, for any price (`PriceFromReading.rare`), and for one link by itself given that a quiet link is the least for the rest (`OneLink.one_link`). No top on a link and no budget is put in | `few_at_all_times` |

**Capacity is not a premise of its own.** The budget is `w + 2B`, and this is what the kept bill leaves.

**This is a link, and not a line.** A line of many links with a charge at each end is a system of its own, with its own weight (`LineWeight`). Do not use the price of a link as the whole bill of a line whose ends move.

**This is one of three systems.** A link has a room, a record and an interface, as a nucleon has. This table is the record. The room is the reading of the triangles (`E8Transitions.Readers`), and the interface is the hop that writes (`LinkWorld`, `E8Transitions.RootHop`). `PriceFromReading` has the three side by side.

**What the link rests on.** Not on the pulse: each tick that loses nothing and keeps the bill gives the same pillars and the same held records (`AnyTick`). The price of a hop is a unit, and it is one for all twelve roots (`AnyTick.unit`, `one_price`).

**What is asked of the link system beyond this module:**
1. That the tick of E8 keeps a bill with hops and prices in it. This is the Governor of a record. That the machine has such a tick is not shown.
2. Which slots of the machine hold the value of a link.
3. The size of `q`. It is made by the number of readers (`E8Transitions.ChannelReaders`), and `α` stays as it is.
-/

noncomputable section
namespace E8Action.LinkPillars
open Finset Matrix OnePulse

/-! ## Map and Margin -/

/-- **The two ends of a link read opposite numbers.** -/
theorem ends_read {V E : Type} [DecidableEq V] (src tgt : E → V) (e : E) (n : ℤ) (two : src e ≠ tgt e) :
    LinkWorld.law src tgt (0, Finsupp.single e n) (src e) = -LinkWorld.law src tgt (0, Finsupp.single e n) (tgt e) := by
  simp [LinkWorld.law, FieldMoves.out_single, two, two.symm]

/-- **Two messages differ by one unit at least.** -/
theorem one_apart {n m : ℤ} (h : n ≠ m) : 1 ≤ |n - m| := Int.one_le_abs (sub_ne_zero.2 h)

/-- **A hop writes one unit on its own link.** -/
theorem hop_writes {V E : Type} [DecidableEq V] [DecidableEq E] (src tgt : E → V) (p : FieldMoves.Dart E) (s : LinkWorld.World V E) :
    |(LinkWorld.hop src tgt p s).2 p.1 - s.2 p.1| = 1 := by
  obtain ⟨e, d⟩ := p
  cases d <;> simp [LinkWorld.hop, FieldMoves.sign]

/-! ## Toll -/

/-- **Each number but zero costs half a unit at least.** -/
theorem least_toll {q : ℝ} (hq : 0 < q) {n : ℤ} (h : n ≠ 0) : q / 2 ≤ q * (n : ℝ) ^ 2 / 2 := by
  have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (show 0 < n ^ 2 by positivity)
  nlinarith

/-! ## Capacity -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mean of a price that each state has by itself. -/
theorem mean_price (w : ι → ℝ) (φ : ι → ℂ) : mean (diagonal fun i => (w i : ℂ)) φ = ((∑ i, w i * ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [mean, mulVec_diagonal, dotProduct, Pi.star_apply]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  have : star (φ i) * φ i = (‖φ i‖ : ℂ) ^ 2 := by simpa using Complex.conj_mul' (φ i)
  linear_combination (w i : ℂ) * this

/-- **Large numbers are rare, at all times.** `num i` is the number on one link in the state `i`, and `w i` is the price of all links, so at least that of this one. -/
theorem few_at_all_times {M : Matrix ι ι ℂ} {w : ι → ℝ} (h : (diagonal (fun i => (w i : ℂ)) + M)ᴴ = diagonal (fun i => (w i : ℂ)) + M)
    {ψ : ι → ℂ} {B q : ℝ} (hq : 0 < q) (num : ι → ℤ) (pays : ∀ i, q * (num i : ℝ) ^ 2 / 2 ≤ w i)
    (small : ∀ n : ℕ, ‖mean M ((pulse (diagonal (fun i => (w i : ℂ)) + M) ^ n) *ᵥ ψ)‖ ≤ B) (n : ℕ) {N : ℕ} (hN : 0 < N) :
    ∑ i with (N : ℤ) ≤ |num i|, ‖((pulse (diagonal (fun i => (w i : ℂ)) + M) ^ n) *ᵥ ψ) i‖ ^ 2 ≤ 2 * (∑ i, w i * ‖ψ i‖ ^ 2 + 2 * B) / (q * N ^ 2) := by
  have g := field_refuses h small n
  set φ := (pulse (diagonal (fun i => (w i : ℂ)) + M) ^ n) *ᵥ ψ
  rw [mean_price, mean_price, ← Complex.ofReal_sub, Complex.norm_real] at g
  have up : ∑ i, w i * ‖φ i‖ ^ 2 ≤ ∑ i, w i * ‖ψ i‖ ^ 2 + 2 * B := by linarith [le_abs_self (∑ i, w i * ‖φ i‖ ^ 2 - ∑ i, w i * ‖ψ i‖ ^ 2), Real.norm_eq_abs (∑ i, w i * ‖φ i‖ ^ 2 - ∑ i, w i * ‖ψ i‖ ^ 2)]
  have pos : ∀ i, 0 ≤ w i := fun i => le_trans (by positivity) (pays i)
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ (by positivity), sum_mul]
  have low : ∑ i with (N : ℤ) ≤ |num i|, ‖φ i‖ ^ 2 * (q * N ^ 2) ≤ ∑ i with (N : ℤ) ≤ |num i|, 2 * (w i * ‖φ i‖ ^ 2) := by
    refine sum_le_sum fun i hi => ?_
    have a : (N : ℝ) ≤ |(num i : ℝ)| := by exact_mod_cast (mem_filter.1 hi).2
    have b : (N : ℝ) ^ 2 ≤ (num i : ℝ) ^ 2 := by rw [← sq_abs (num i : ℝ)]; gcongr
    have c : q * N ^ 2 ≤ 2 * w i := by nlinarith [pays i]
    nlinarith [sq_nonneg ‖φ i‖]
  have all : ∑ i with (N : ℤ) ≤ |num i|, 2 * (w i * ‖φ i‖ ^ 2) ≤ ∑ i, 2 * (w i * ‖φ i‖ ^ 2) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by have := pos i; positivity
  have total : ∑ i, 2 * (w i * ‖φ i‖ ^ 2) = 2 * ∑ i, w i * ‖φ i‖ ^ 2 := (mul_sum ..).symm
  linarith

/-! ## An example -/

/-- **A smallest world that meets the premises.** One link with the numbers `−1`, `0`, `1`, the price `n²/2`, and a term that joins neighbours. Its total is its own mirror, as `few_at_all_times` asks. -/
theorem small_world : ∃ (M : Matrix (Fin 3) (Fin 3) ℂ) (num : Fin 3 → ℤ), M ≠ 0 ∧ num 0 ≠ num 1 ∧
    (diagonal (fun i => (((num i : ℝ) ^ 2 / 2 : ℝ) : ℂ)) + M)ᴴ = diagonal (fun i => (((num i : ℝ) ^ 2 / 2 : ℝ) : ℂ)) + M := by
  refine ⟨!![0, 1, 0; 1, 0, 1; 0, 1, 0], ![-1, 0, 1], fun h => by simpa using congrFun (congrFun h 0) 1, by decide, ?_⟩
  rw [conjTranspose_add, diagonal_conjTranspose]
  congr 1
  · congr 1; funext i; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

end E8Action.LinkPillars
