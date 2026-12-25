import E8Transitions.Neighbours

/-!
# If only some links are active

A link belongs to two sites. Suppose that a link carries the field only if it is active, and that the set of active links is any set, and can change at each tick. Does the pull get lost?

**No. It gets squeezed.** `w x y` is the strength of a link, zero if it is not active.
* `flux_out`: what goes out of a region through its active links is the whole source inside. This holds for each set of links. So a gap does not weaken the total.
* `each_link`: if the region has `n` active links out and they pull alike, each has the share `M/n`. **Fewer links give a stronger pull on each.**
* `cut_off`: if no active link goes out, the source inside must add up to zero. So a node with gaps on all sides could pull nothing outside.

**A sky with gaps would look like more mass.** Let a thing go round at the distance `r`, with `n r` active links through the shell. Then `v² = r M / n r` (`turn`).

| Active links through the shell | Speed | Theorem |
| --- | --- | --- |
| As `r²`, all of them | Falls as `1/√r` | `full_shell` |
| As `r` | The same at each distance | `flat_iff` |

`seems`: read with all links, the mass seems to be larger by the ratio of all links to active links.

**Does E8 have such gaps?** Not in the machine of `E8Action`. A cell with no node is a record too: it refreshes, has its capacity and persists (`Execution.VacuumCell.reference_persists`), and the field law joins each site to its neighbours, node or not. So all links are active, and the shell is full.

**Few events.** `few_active`: if the field comes in whole events, at most `M` links of a shell can have one at a tick. So far out most links are idle at each tick, and the active ones change. `mean_event`: but the mean over the shell is still `M/n`. If the answer to an event is linear, a slow thing sees the full shell.
-/

noncomputable section
open Finset
namespace E8Transitions.ActiveLinks

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The field law with a strength for each link. -/
def lap (w : X → X → ℝ) (φ : X → ℝ) (x : X) : ℝ := ∑ y, w x y * (φ x - φ y)

/-- **What goes out is what is inside**, for each set of active links. -/
theorem flux_out {w : X → X → ℝ} (sym : ∀ x y, w x y = w y x) (φ : X → ℝ) (R : Finset X) :
    ∑ x ∈ R, lap w φ x = ∑ x ∈ R, ∑ y ∈ Rᶜ, w x y * (φ x - φ y) := by
  have inner : ∑ x ∈ R, ∑ y ∈ R, w x y * (φ x - φ y) = 0 := by
    have e : ∑ x ∈ R, ∑ y ∈ R, w x y * (φ x - φ y) = -∑ x ∈ R, ∑ y ∈ R, w x y * (φ x - φ y) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun y _ => by rw [sym y x]; ring
    linarith
  calc _ = ∑ x ∈ R, (∑ y ∈ R, w x y * (φ x - φ y) + ∑ y ∈ Rᶜ, w x y * (φ x - φ y)) := sum_congr rfl fun x _ => (sum_add_sum_compl R _).symm
    _ = _ := by rw [sum_add_distrib, inner, zero_add]

/-- **Each link has its share.** `L` are the active links out of the region, and they pull alike. -/
theorem each_link {w : X → X → ℝ} (sym : ∀ x y, w x y = w y x) {φ s : X → ℝ} (law : ∀ x, lap w φ x = s x) (R : Finset X) (L : Finset (X × X)) (hL : L ⊆ R ×ˢ Rᶜ) (ne : L.Nonempty) {p : ℝ}
    (alike : ∀ l ∈ L, w l.1 l.2 * (φ l.1 - φ l.2) = p) (idle : ∀ l ∈ R ×ˢ Rᶜ, l ∉ L → w l.1 l.2 = 0) : p = (∑ x ∈ R, s x) / L.card := by
  have f := flux_out sym φ R
  rw [← sum_product', ← sum_subset hL fun l h n => by rw [idle l h n, zero_mul], sum_congr rfl alike, sum_const, nsmul_eq_mul, sum_congr rfl fun x _ => law x] at f
  rw [f, mul_div_cancel_left₀]
  exact_mod_cast (card_pos.2 ne).ne'

/-- **With gaps on all sides nothing comes out.** -/
theorem cut_off {w : X → X → ℝ} (sym : ∀ x y, w x y = w y x) {φ s : X → ℝ} (law : ∀ x, lap w φ x = s x) (R : Finset X) (gap : ∀ x ∈ R, ∀ y ∈ Rᶜ, w x y = 0) : ∑ x ∈ R, s x = 0 := by
  rw [← sum_congr rfl fun x _ => law x, flux_out sym]
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by rw [gap x hx y hy, zero_mul]

/-! ## Going round -/

/-- The square of the speed of a thing that goes round at `r`: the pull on it is `M / n r`. -/
def turn (M : ℝ) (n : ℝ → ℝ) (r : ℝ) : ℝ := r * (M / n r)

/-- **All links.** The square of the speed falls as `1/r`. -/
theorem full_shell (M : ℝ) {c r : ℝ} (hr : r ≠ 0) : turn M (fun r => c * r ^ 2) r = M / c / r := by
  unfold turn; field_simp

/-- **The speed is the same at each distance** exactly if the active links go as `r`. -/
theorem flat_iff {M : ℝ} (hM : M ≠ 0) {n : ℝ → ℝ} (pos : ∀ r, 0 < r → 0 < n r) : (∀ r, 0 < r → turn M n r = turn M n 1) ↔ ∀ r, 0 < r → n r = n 1 * r := by
  have h1 := (pos 1 one_pos).ne'
  refine forall₂_congr fun r hr => ?_
  have h := (pos r hr).ne'
  unfold turn
  constructor
  · intro e
    field_simp at e
    linarith
  · intro e; rw [e]; field_simp

/-- **The mass seems larger** by the ratio of all links to active links. -/
theorem seems {M a r : ℝ} {n : ℝ → ℝ} (ha : a ≠ 0) (hn : n r ≠ 0) : turn (M * (a / n r)) (fun _ => a) r = turn M n r := by
  unfold turn; field_simp

/-! ## Whole events -/

/-- **Few links are active at a tick**: at most as many as there are events. -/
theorem few_active {L : Type*} [Fintype L] (events : L → ℕ) : (univ.filter fun l => events l ≠ 0).card ≤ ∑ l, events l := by
  rw [card_eq_sum_ones]
  exact (sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hl).2).trans (sum_le_sum_of_subset (filter_subset _ _))

/-- **The mean stays.** Over `T` ticks with `M` events each, and if each link has the same number in all, a link has `M/n` for each tick. -/
theorem mean_event {L : Type*} [Fintype L] [Nonempty L] {T M k : ℕ} (hT : 0 < T) (events : ℕ → L → ℕ) (all : ∀ t, ∑ l, events t l = M) (even : ∀ l, ∑ t ∈ range T, events t l = k) :
    (k : ℝ) / T = M / Fintype.card L := by
  have e : Fintype.card L * k = T * M := by
    have := sum_comm (s := univ) (t := range T) (f := fun l t => events t l)
    simpa [even, all] using this
  have h : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have t : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [div_eq_div_iff t h]
  have : ((Fintype.card L * k : ℕ) : ℝ) = ((T * M : ℕ) : ℝ) := by rw [e]
  push_cast at this; linarith

end E8Transitions.ActiveLinks
