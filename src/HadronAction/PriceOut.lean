import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# What does the price of a link decide, and what not?

Three quarks with no mass hop, and a line that joins them has a price `s` for its length. Make the state wider by `l`, with its shape kept. The hops then cost `K/l`, for a hop has no length of its own, and the line costs `l P`.

**1. If links are far smaller than the whole, the price drops out.**
* `balance`: at the least bill the hops and the line cost the same, `K = P`. So the bill is `2 K`.
* `any_price`: another price is another size of the same state. Then **the bill times the size is one number of the shape**, the same for each price. So the row's `4` can not fix a price there, and no price can mend a wrong number.
* `exchange`: an attraction with no length of its own, `−Q/l`, stays in this number. So there the strength of the exchange of colours decides, and not the price: `2 (K − Q)` in place of `2 K`.

**2. If the whole is about a link wide, the price is read**, for a hop has a least length then. One number `n`, the readers of a triangle, sets the price of each length of a line (`E8Transitions.Readers`).

**3. What fixes `n` with no reading of the zero** (`meets`). The zero of the total is free (`TotalPillars.zero_from_motion`), so the rate at rest can be any number. The inertia can not. If the total with no zero put in is to keep the common speed, its rate and its
inertia are one number. They go apart to both sides, so there is an `n` where they meet.

**By number** (`tools/link_price.cpp`, `tools/nucleon_moves.py`): the inertia is above the rate for `n = 2.1` and below it for `n = 2.2`. They meet at about `2.13`. There the rate times the size is about `3.83`, and nothing was asked of it. A quark
spends `0.70` of its bill on its hold (`E8Transitions.HeldSpin`).

**Limits.** Quarks with no mass, and only the upper waves of a free quark. With all filled waves the spin that a quark keeps is far more, `0.97` (`tools/nucleon_shell.py`, `VacuumRoom`), so the `0.70` is a number of this model. `continuous` and the two sides in `meets` are by number for the total of a nucleon.
-/

namespace HadronAction.PriceOut

/-- **At the least bill the hops and the line cost the same.** -/
theorem balance {K P : ℝ} (least : ∀ l : ℝ, 0 < l → K + P ≤ K / l + l * P) : K = P := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · -- a little smaller is cheaper
    rcases le_or_gt K 0 with k | k
    · have := least (1 / 2) (by norm_num)
      norm_num at this
      linarith
    · have q := least (K / P) (div_pos k (k.trans h))
      have P0 : P ≠ 0 := (k.trans h).ne'
      have K0 : K ≠ 0 := k.ne'
      have e : K / (K / P) + K / P * P = P + K := by field_simp
      have half := least ((K + P) / (2 * P)) (by apply div_pos <;> linarith)
      have pos : 0 < K + P := by linarith
      have e2 : K / ((K + P) / (2 * P)) + (K + P) / (2 * P) * P = 2 * K * P / (K + P) + (K + P) / 2 := by field_simp
      rw [e2] at half
      have : (K + P) / 2 * (K + P) ≤ 2 * K * P := by
        have : (K + P) / 2 ≤ 2 * K * P / (K + P) := by linarith
        exact (le_div_iff₀ pos).1 this
      nlinarith [sq_pos_of_pos (sub_pos.2 h)]
  · rcases le_or_gt P 0 with p | p
    · have := least 2 (by norm_num)
      linarith
    · have K0 : 0 < K := p.trans h
      have half := least ((K + P) / (2 * P)) (by apply div_pos <;> linarith)
      have pos : 0 < K + P := by linarith
      have e2 : K / ((K + P) / (2 * P)) + (K + P) / (2 * P) * P = 2 * K * P / (K + P) + (K + P) / 2 := by field_simp
      rw [e2] at half
      have : (K + P) / 2 * (K + P) ≤ 2 * K * P := by
        have : (K + P) / 2 ≤ 2 * K * P / (K + P) := by linarith
        exact (le_div_iff₀ pos).1 this
      nlinarith [sq_pos_of_pos (sub_pos.2 h)]

/-- **Each price has its own size, and the bill times the size is the same.** The state for the price `s` has the hops `K` and the size `R`. For the price `c² s` it is `c` times smaller, and there too hops and line cost the same. -/
theorem any_price {K s D R c : ℝ} (hc : 0 < c) (held : K = s * D) :
    c * K = (c ^ 2 * s) * (D / c) ∧ (c * K + (c ^ 2 * s) * (D / c)) * (R / c) = (K + s * D) * R := by
  constructor
  · rw [held]; field_simp
  · field_simp

/-- **With an exchange that has no length of its own**, the bill is twice the hops less the exchange. -/
theorem exchange {K Q P : ℝ} (least : ∀ l : ℝ, 0 < l → (K - Q) + P ≤ (K - Q) / l + l * P) : (K - Q) + P = 2 * (K - Q) := by
  rw [← balance least]; ring

/-- **Where rate and inertia meet.** -/
theorem meets {rate inertia : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (cr : ContinuousOn rate (Set.Icc a b)) (ci : ContinuousOn inertia (Set.Icc a b))
    (below : rate a ≤ inertia a) (above : inertia b ≤ rate b) : ∃ n ∈ Set.Icc a b, rate n = inertia n := by
  have h := intermediate_value_Icc ab (cr.sub ci)
  obtain ⟨n, m, e⟩ := h (show (0 : ℝ) ∈ Set.Icc (rate a - inertia a) (rate b - inertia b) from ⟨by linarith, by linarith⟩)
  exact ⟨n, m, by simpa [sub_eq_zero] using e⟩

end HadronAction.PriceOut
