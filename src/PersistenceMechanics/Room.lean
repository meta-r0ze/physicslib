import PersistenceMechanics.HazardForm
import Mathlib.Data.Fintype.Card

/-!
# Growth and decay use the same mathematics

**The law.** `growth_form`: if growth has one currency, no memory, and more of it never shrinks the whole, then size goes as
`exp(β s)` with one `β ≥ 0`. This is `HazardForm.continuous_form` read upward. A steady surplus grows as a steady cost decays.

**The direction.** Let the update lose nothing and let it run the same way backward, as it does with a direction bit
(`Turning.flip_turn`). Let `A` and `B` be two finite sets of states.
* `flow_balance`: as many states go from `A` to `B` in a tick as go from `B` to `A`.
* `share_balance`: so the share of `A` that goes to `B`, times the number of states in `A`, is the same both ways.
* `more_room_wins`: the share is larger toward the set with more states, whenever any state crosses.

So a decay and a growth are not opposites. Both go to where there are more states. The opposite of both is the way back.

* `one_more_site`: a new site with `q` states is added `q` times as readily as it is removed.
* `unused_site`: with `q = 1`, which is a site that can only be empty, both happen equally and there is no net growth.

**Premise for reading a share as a rate:** every state in the set is equally likely. No substrate is used.
-/

namespace PersistenceMechanics.Room
open Finset

/-- **Steady growth is exponential.** -/
theorem growth_form (F : ℝ → ℝ) (hpos : ∀ s, 0 ≤ s → 0 < F s)
    (mult : ∀ a b, 0 ≤ a → 0 ≤ b → F (a + b) = F a * F b)
    (more : ∀ a b, 0 ≤ a → a ≤ b → F a ≤ F b) : ∃ β, 0 ≤ β ∧ ∀ s, 0 ≤ s → F s = Real.exp (β * s) := by
  obtain ⟨β, hβ, h⟩ := HazardForm.continuous_form (fun s => (F s)⁻¹) (fun s hs => inv_pos.2 (hpos s hs))
    (fun a b ha hb => by simp only [mult a b ha hb, mul_inv])
    fun a b ha hab => inv_anti₀ (hpos a ha) (more a b ha hab)
  exact ⟨β, hβ, fun s hs => by rw [← inv_inv (F s), h s hs, ← Real.exp_neg]; ring_nf⟩

variable {S : Type*} [DecidableEq S]

/-- The states in `A` that a tick takes into `B`. -/
def cross (step : S → S) (A B : Finset S) : Finset S := A.filter fun x => step x ∈ B

/-- The share of `A` that a tick takes into `B`. -/
noncomputable def share (step : S → S) (A B : Finset S) : ℝ := (cross step A B).card / A.card

/-- **As many go as come back.** `back` turns the direction of time around and leaves `A` and `B` as they are. -/
theorem flow_balance {step back : S → S} (undo : ∀ x, back (step (back (step x))) = x) (twice : ∀ x, back (back x) = x)
    {A B : Finset S} (hA : ∀ x, back x ∈ A ↔ x ∈ A) (hB : ∀ x, back x ∈ B ↔ x ∈ B) :
    (cross step A B).card = (cross step B A).card := by
  have once (x : S) : step (back (step x)) = back x := by rw [← undo x, twice, undo]
  refine card_nbij' (fun x => back (step x)) (fun x => back (step x)) ?_ ?_ (fun x _ => undo x) fun x _ => undo x
  · intro x hx
    simp only [cross, coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨(hB _).2 hx.2, by rw [once]; exact (hA _).2 hx.1⟩
  · intro x hx
    simp only [cross, coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨(hA _).2 hx.2, by rw [once]; exact (hB _).2 hx.1⟩

section
variable {step back : S → S} (undo : ∀ x, back (step (back (step x))) = x) (twice : ∀ x, back (back x) = x)
  {A B : Finset S} (hA : ∀ x, back x ∈ A ↔ x ∈ A) (hB : ∀ x, back x ∈ B ↔ x ∈ B)
include undo twice hA hB

/-- **Share times number is the same both ways.** -/
theorem share_balance (a : A.Nonempty) (b : B.Nonempty) : share step A B * A.card = share step B A * B.card := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast a.card_pos.ne'
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast b.card_pos.ne'
  rw [share, share, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ hb, flow_balance undo twice hA hB]

/-- **The larger set wins.** -/
theorem more_room_wins (some_ : (cross step A B).Nonempty) (b : B.Nonempty) :
    share step B A < share step A B ↔ A.card < B.card := by
  have a : A.Nonempty := some_.mono (filter_subset _ _)
  have e := flow_balance undo twice hA hB
  have hc : (0 : ℝ) < (cross step A B).card := by exact_mod_cast some_.card_pos
  rw [share, share, ← e, div_lt_div_iff_of_pos_left hc (by exact_mod_cast b.card_pos) (by exact_mod_cast a.card_pos)]
  exact_mod_cast Iff.rfl

/-- **One more site.** `A` holds the states on `n` sites and `B` those on `n + 1`, with `q` states for each site. -/
theorem one_more_site {q n : ℕ} (hq : 0 < q) (cA : A.card = q ^ n) (cB : B.card = q ^ (n + 1)) :
    share step A B = q * share step B A := by
  have hA0 : 0 < A.card := cA ▸ pow_pos hq n
  have h := share_balance undo twice hA hB (card_pos.1 hA0) (card_pos.1 (cB ▸ pow_pos hq _))
  have hp : ((q : ℝ) ^ n) ≠ 0 := by positivity
  rw [cA, cB] at h
  push_cast at h
  exact mul_right_cancel₀ hp (by rw [h]; ring)

/-- **A site that can only be empty is no gain.** -/
theorem unused_site {n : ℕ} (cA : A.card = 1 ^ n) (cB : B.card = 1 ^ (n + 1)) : share step A B = share step B A := by
  simpa using one_more_site undo twice hA hB one_pos cA cB
end

end PersistenceMechanics.Room
