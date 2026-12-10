import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Expected transition counts on a finite cycle

PM defines the operational cost rate as toll × frequency of transitions (`Z ≈ c₀ f`), sums
pillar costs (`Z_net = Σ Zᵢ`) and only then exponentiates for survival (`P = exp(−β S)`).
This module states that arithmetic for any finite label space. It names no substrate.

* `prob`: the uniform probability of an event. A substrate supplies the label space; Closure
  (no preferred label) makes the measure uniform there.
* `expected_count_linear`: the expected count of transitions from several indicator events is
  the sum of their probabilities. Terms add with unit weight. A probability enters as itself
  (an expected count), not as `−log p`. The single weight is the toll `c₀`.
* `removal_subtracts`: a pillar that removes transitions `A` from a baseline `B` lowers the
  count by `prob A`. This is the only source of a minus sign; see `LedgerSigns` for the
  baseline-relative ledger.
* `removal_subtracts_weight`: the same for any additive weight on transitions, not only the
  uniform one: removing `A ⊆ B` lowers the weight by the weight of `A`.
* `survival_factorizes`: with hazard `β · Z_net`, survival per cycle is the product of the
  per-pillar factors `exp(−β Zᵢ)`. The exponential sits outside the sum.

The vacuum instance (uncoordinated vacuum transitions as baseline) is `PMSubstrate.NetCost`.
-/

noncomputable section
namespace PersistenceMechanics.EventCount
open Finset

variable {Ω : Type*} [Fintype Ω]

/-- Uniform probability of an event `E ⊆ Ω`. -/
def prob (E : Finset Ω) : ℝ := E.card / Fintype.card Ω

/-- Expected number of transitions in a cycle, each event contributing one transition of toll
`c₀` when it occurs. -/
def expectedCost [DecidableEq Ω] (c₀ : ℝ) {k : ℕ} (E : Fin k → Finset Ω) : ℝ :=
  (∑ ω, c₀ * ∑ i, if ω ∈ E i then (1 : ℝ) else 0) / Fintype.card Ω

/-- **Linearity**: costs of pillar events add, each with weight `c₀`. -/
theorem expected_count_linear [DecidableEq Ω] (c₀ : ℝ) {k : ℕ} (E : Fin k → Finset Ω) :
    expectedCost c₀ E = c₀ * ∑ i, prob (E i) := by
  have hcount : ∀ i, (∑ ω, if ω ∈ E i then (1 : ℝ) else 0) = (E i).card := by
    intro i; rw [Finset.sum_boole]; simp
  unfold expectedCost prob
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hcount i), Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Removal subtracts.** If a regulating pillar suppresses the transitions `A` out of the
baseline transitions `B`, the realized count drops by exactly the probability of `A`. -/
theorem removal_subtracts [DecidableEq Ω] (A B : Finset Ω) (h : A ⊆ B) :
    prob (B \ A) = prob B - prob A := by
  unfold prob
  rw [Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h), sub_div]

omit [Fintype Ω] in
/-- **Removal subtracts, for any additive weight.** If the transitions `A` are removed from the
baseline `B` (`A ⊆ B`), the remaining weight is the baseline weight minus the weight of `A`. The
weight `w` is an input (for example a readout probability per transition); `prob` is the uniform
case. -/
theorem removal_subtracts_weight [DecidableEq Ω] (w : Ω → ℝ) (A B : Finset Ω) (h : A ⊆ B) :
    ∑ x ∈ B \ A, w x = ∑ x ∈ B, w x - ∑ x ∈ A, w x := by
  rw [eq_sub_iff_add_eq, Finset.sum_sdiff h]

/-- **Survival factorizes** over pillars, so the cost inside the exponential is the plain sum. -/
theorem survival_factorizes (β : ℝ) {k : ℕ} (Z : Fin k → ℝ) :
    Real.exp (-β * ∑ i, Z i) = ∏ i, Real.exp (-β * Z i) := by
  rw [Finset.mul_sum, ← Real.exp_sum]

theorem prob_nonneg (E : Finset Ω) : 0 ≤ prob E := by unfold prob; positivity

end PersistenceMechanics.EventCount
