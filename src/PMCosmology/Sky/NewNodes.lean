import PMCosmology.Sky.Neighbours

/-!
# A new node: its links, its pull, and what it does to the growth

This asks what a new node would do. It shows no event that makes one.

**Its links.** Links belong to sites. A new node is one step from an old one, so it lands on a site that has its links already.
* `born_linked`: at its birth it is within one hop of the old node. If its step in space is another one, this link ends (`Neighbours.nodes_part`).

**Its pull.** It pulls as each node, from its site.
* `paid_inside`: if the birth is paid by what is in the region, the source inside is the same, and nothing changes outside. `Birth.rest_splits` is of this kind: a stored tick is used up.
* `unpaid_pulls`: if it is not, there is more load, and the pull on a length is stronger. **So more nodes slow the growth of the distances.**

**Can births push?** In the law of a measure that changes (`Growth`), a load whose total grows has a pressure below zero (`TwoAccounts.ledger_law`). Let the total go as the length to the power `k`.
* `creation_law`: the growth speeds up by `(k − 1) ρ / 6`. So births push **only if the number of nodes grows faster than the length**, `k > 1`.
* `kept_never`: if births keep the sum of the ticks, `k = 0`, and they do not push.

| Births | `k` | Growth |
| --- | --- | --- |
| Paid from a store, or none | `0` | Slows |
| One new node for each step of the length | `1` | One rate |
| Enough to keep the space as full as before | `3` | Speeds up |

So a push asks for new nodes that nobody pays for, more than one for each step of the length, everywhere alike. PM does not forbid a birth that does not keep the sum (`Reproduction.more_nodes_obey`), but no event of E8 is known that does it.
It could not last (`Ceiling.addresses_tame`). In the account of nodes that move in a fixed space, such births only add to the pull. **New nodes are more things. Speeding up is more distance.**
-/

noncomputable section
open Finset
namespace PMCosmology.NewNodes
open E8Transitions
open E8Action E8Action.ClockRing Space Differences

/-- **It is linked at its birth.** -/
theorem born_linked {r : V} (h : Forward r) (x : V) : Space.dist (x + r) x ≤ 1 := by
  have := one_hop h
  unfold Space.dist
  rwa [← point_sub, add_sub_cancel_left]

/-- **Paid inside, nothing changes outside.** -/
theorem paid_inside {X : Type*} [Fintype X] [DecidableEq X] (e : Fin 3 → Equiv.Perm X) {φ ψ s t : X → ℝ} (before : ∀ x, ResponseLaw.lap e φ x = s x)
    (after : ∀ x, ResponseLaw.lap e ψ x = t x) (R : Finset X) (paid : ∑ x ∈ R, s x = ∑ x ∈ R, t x) :
    ∑ x ∈ R, ∑ y ∈ Rᶜ, ResponseLaw.summand e ψ x y = ∑ x ∈ R, ∑ y ∈ Rᶜ, ResponseLaw.summand e φ x y := by
  have out (φ : X → ℝ) : ∑ x ∈ R, ResponseLaw.lap e φ x = ∑ x ∈ R, ∑ y ∈ Rᶜ, ResponseLaw.summand e φ x y := by
    have inner : ∑ x ∈ R, ∑ y ∈ R, ResponseLaw.summand e φ x y = 0 := by
      have h : ∑ x ∈ R, ∑ y ∈ R, ResponseLaw.summand e φ x y = -∑ x ∈ R, ∑ y ∈ R, ResponseLaw.summand e φ x y := by
        conv_lhs => rw [sum_comm]
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun x _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun y _ => ResponseLaw.summand_antisymm e φ x y
      linarith
    simp only [ResponseLaw.lap]
    rw [← zero_add (∑ x ∈ R, ∑ y ∈ Rᶜ, _), ← inner, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_add_sum_compl R _).symm
  rw [← out, ← out, sum_congr rfl fun x _ => before x, sum_congr rfl fun x _ => after x, paid]

/-- **Not paid, it pulls more.** -/
theorem unpaid_pulls {N N' x : ℝ} (hx : 0 < x) (h : N < N') : patch 0 N' x < patch 0 N x := by
  unfold patch
  have : N / (6 * x ^ 2) < N' / (6 * x ^ 2) := div_lt_div_of_pos_right h (by positivity)
  linarith

/-- **What creation does** in the law of a measure that changes: `a''/a = H² − (ρ + p)/2`, with the pressure `−kρ/3` of a total that goes as `aᵏ`. -/
theorem creation_law {H ρ k : ℝ} (law : 3 * H ^ 2 = ρ) : H ^ 2 - (ρ + -k * ρ / 3) / 2 = (k - 1) * ρ / 6 := by linarith

/-- **It pushes only above one.** -/
theorem pushes_iff {H ρ k : ℝ} (law : 3 * H ^ 2 = ρ) (hρ : 0 < ρ) : 0 < H ^ 2 - (ρ + -k * ρ / 3) / 2 ↔ 1 < k := by
  rw [creation_law law]
  constructor
  · intro h; nlinarith
  · intro h; have := mul_pos (sub_pos.2 h) hρ; linarith

/-- **With a kept sum it never pushes.** -/
theorem kept_never {H ρ : ℝ} (law : 3 * H ^ 2 = ρ) (hρ : 0 < ρ) : H ^ 2 - (ρ + -0 * ρ / 3) / 2 < 0 := by rw [creation_law law]; linarith

end PMCosmology.NewNodes
