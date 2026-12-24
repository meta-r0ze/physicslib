import E8Transitions.Protocol
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Moving a row up by one, one site per tick

`Protocol.one_on_ray` adds a node by moving a whole ray up by one link. This is one way to do it in steps that read one
site each. One node is out of place. Each tick it takes the place of the next node, which is then out of place.

* `shift_bijective`: nothing is lost. `keeps`: the number of nodes is unchanged.
* `shift_run`: the row behind is whole.
* `writes_iff`, `free_in_empty`: a tick writes only where two nodes differ. In empty space it writes nothing.
* `moved`: with one new node in each `m` places, the node at the distance `k` has moved by `k/m`. This is Hubble's law.

This shows that a local step exists. It is not a claim that the substrate adds sites in this way.
-/

namespace E8Transitions.Shift
open Finset

variable {A : Type*}

/-- The place reached, the node out of place, and what each site of the row holds. `none` is no node. -/
structure State (A : Type*) where
  at_ : ℤ
  hand : Option A
  row : ℤ → Option A

/-- One tick: swap the hand with this site and go on. -/
def shift (s : State A) : State A := ⟨s.at_ + 1, s.row s.at_, Function.update s.row s.at_ s.hand⟩

/-- The tick undone. -/
def unshift (s : State A) : State A :=
  ⟨s.at_ - 1, s.row (s.at_ - 1), Function.update s.row (s.at_ - 1) s.hand⟩

/-- **Nothing is lost.** -/
theorem shift_bijective : Function.Bijective (shift (A := A)) :=
  Function.bijective_iff_has_inverse.2 ⟨unshift, fun s => by simp [shift, unshift], fun s => by simp [shift, unshift]⟩

/-- **The row behind is whole**, moved up by one. -/
theorem shift_run (new : Option A) (row : ℤ → Option A) (n : ℕ) :
    shift^[n + 1] ⟨0, new, row⟩ =
      ⟨n + 1, row n, fun k => if k = 0 then new else if 0 < k ∧ k ≤ n then row (k - 1) else row k⟩ := by
  induction n with
  | zero =>
    simp only [shift, Function.iterate_succ_apply, Function.iterate_zero, id, Nat.cast_zero, zero_add]
    congr 1
    funext k
    by_cases h : k = 0
    · subst h; simp
    · have : ¬ (0 < k ∧ k ≤ 0) := by omega
      simp [h, this]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [shift]
    push_cast
    have h0 : ¬ ((n : ℤ) + 1 = 0) := by omega
    have h1 : ¬ (0 < (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ n) := by omega
    congr 1
    · simp only [h0, h1, ite_false]
    · funext k
      by_cases hk : k = n + 1
      · subst hk
        have h2 : 0 < (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ n + 1 := by omega
        simp [h0, h2]
      · rw [Function.update_of_ne hk]
        by_cases k0 : k = 0
        · simp [k0]
        · have e : (0 < k ∧ k ≤ (n : ℤ)) ↔ (0 < k ∧ k ≤ (n : ℤ) + 1) := by omega
          simp only [k0, ite_false, e]

/-- **A tick writes only where the nodes differ.** -/
theorem writes_iff (s : State A) : (shift s).row = s.row ↔ s.hand = s.row s.at_ := by
  simp only [shift]
  exact Function.update_eq_self_iff

/-- **Free in empty space.** -/
theorem free_in_empty (r : Option A) (p : ℤ) (n : ℕ) : shift^[n] ⟨p, r, fun _ => r⟩ = ⟨p + n, r, fun _ => r⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [shift, Nat.cast_succ, Function.update_eq_self]
    congr 1; ring

/-- **A tick makes no nodes.** Whatever is counted, hand and row together keep their total. -/
theorem keeps {M : Type*} [AddCommMonoid M] (count : Option A → M) (s : State A) (F : Finset ℤ) (h : s.at_ ∈ F) :
    count (shift s).hand + ∑ k ∈ F, count ((shift s).row k) = count s.hand + ∑ k ∈ F, count (s.row k) := by
  simp only [shift]
  rw [← add_sum_erase F _ h, ← add_sum_erase F (fun k => count (s.row k)) h, Function.update_self,
    sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
  exact add_left_comm _ _ _

/-- **The farther, the faster.** One new node goes in at each `m`-th place. The node at `k` is moved once for each new node
before it. -/
theorem moved (m k : ℕ) : #{e ∈ range k | m ∣ e + 1} = k / m := Nat.card_multiples k m

end E8Transitions.Shift
