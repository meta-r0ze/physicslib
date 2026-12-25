import PersistenceMechanics.Growth

/-!
# What can form can break

A closed update never merges two states (Conservation). Let `S` be a finite set of states, for example all the states in which some parts are close together.

* `no_entry`: if nothing leaves `S`, nothing enters it. So **what is kept for ever in a finite set was always in it.**
* `visit_ends`: if a history enters `S` from outside, it leaves `S` again, and within `|S|` ticks. So **what forms by itself comes apart by itself, with a limit on its life that is a count of states.**
* `settles_never`: a history that stays in `S` from some tick on returns to its first state.
* `lasting_needs_loss`: so if something new is to last, the cost of the whole goes past every bound. Something has to go away for ever.

The states are those of the **whole**. A part can form and last, if another part takes the difference with it and does not come back.
-/

namespace PersistenceMechanics.Capture
open Function Filter Requirements

variable {X : Type*} {f : X → X}

/-- **If nothing leaves, nothing enters.** -/
theorem no_entry (hf : Injective f) {S : Set X} (fin : S.Finite) (keeps : ∀ x ∈ S, f x ∈ S) {x : X} (h : f x ∈ S) : x ∈ S := by
  have e : f '' S = S := Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 keeps) (Set.ncard_image_of_injective S hf).ge fin
  rw [← e] at h
  obtain ⟨y, hy, hyx⟩ := h
  exact hf hyx ▸ hy

/-- **A visit ends**, within as many ticks as there are states. -/
theorem visit_ends (hf : Injective f) (S : Finset X) {x : X} (out : x ∉ S) : ∃ n ≤ S.card, f^[n + 1] x ∉ S := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.card + 1)) (t := S) (f := fun n => f^[n + 1] x)
    (by simp) (fun n hn => h n (by simpa [Nat.lt_succ_iff] using hn))
  have go : ∀ a b, a < b → b ≤ S.card → f^[a + 1] x = f^[b + 1] x → False := fun a b l hb e => by
    have back : x = f^[b - a] x := hf.iterate (a + 1) (by rw [← iterate_add_apply, show a + 1 + (b - a) = b + 1 by omega]; exact e)
    refine out (back ▸ ?_)
    have := h (b - a - 1) (by omega)
    rwa [show b - a - 1 + 1 = b - a by omega] at this
  simp only [Finset.mem_range, Nat.lt_succ_iff] at ha hb
  rcases lt_or_gt_of_ne ne with l | l
  exacts [go a b l hb e, go b a l ha e.symm]

variable {S : Type*} (r : PMRequirements S) (s : S)

/-- **Nothing settles.** A history of bounded cost from some tick on returns to its first state. -/
theorem settles_never {m : ℕ} {c : ℝ} (h : ∀ n, m ≤ n → r.cost (r.step^[n] s) ≤ c) : ∃ n, 0 < n ∧ r.step^[n] s = s :=
  (Growth.repeat_or_grow r s).resolve_right fun t => by
    obtain ⟨n, hn, hm⟩ := ((t.eventually_gt_atTop c).and (eventually_ge_atTop m)).exists
    exact absurd (h n hm) (not_le.2 hn)

/-- **To last, a new thing needs a loss.** If `made` fails at the start and holds from some tick on, the cost of the whole goes past every bound. -/
theorem lasting_needs_loss (made : S → Prop) (h0 : ¬ made s) (N : ℕ) (h : ∀ n, N ≤ n → made (r.step^[n] s)) :
    Tendsto (fun n => r.cost (r.step^[n] s)) atTop atTop :=
  Growth.decay_grows r s (fun x => ¬ made x) h0 N fun n hn => not_not.2 (h n hn)

end PersistenceMechanics.Capture
