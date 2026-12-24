import E8Transitions.Zipper
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# What a zipper costs

An event is a change (`PersistenceMechanics.TickRegistration`: a tick that only returns registers nothing).

* `writes_iff`: a tick of the zipper changes the row exactly where the node in hand differs from the node it meets.
* `free_in_empty`: in empty space every node is the same, so the zipper runs forever and writes nothing. The whole Toll
  is at its ends, the start and the healing.
* `back_is_forward`: undone, a zipper is a zipper that runs the other way. So a start is a healing seen backward, and
  any price that does not depend on the direction of time is the same for both. `Zipper.no_quiet_heal` says that it
  is not free.
* `keeps`: a tick moves nodes and makes none. An empty hand that starts to run leaves a hole behind (`pair`). So a
  zipper that starts from nothing is a node and a hole, and adds nothing on balance.
* `moved`: with one new node in each `m` places, the node at the distance `k` has moved by `k/m`. The farther away, the
  faster: this is Hubble's law, from local steps only.

**Open:** the number of events in one start.
-/

namespace E8Transitions.ZipperToll
open Zipper Finset

variable {A : Type*}

/-- **A tick writes only where the nodes differ.** -/
theorem writes_iff (s : State A) : (zip s).row = s.row ↔ s.hand = s.row s.at_ := by
  simp only [zip]
  exact Function.update_eq_self_iff

/-- **Free in empty space.** -/
theorem free_in_empty (r : Option A) (p : ℤ) (n : ℕ) : zip^[n] ⟨p, r, fun _ => r⟩ = ⟨p + n, r, fun _ => r⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [zip, Nat.cast_succ, Function.update_eq_self]
    congr 1; ring

/-- The row seen from the other end. -/
def mirror (s : State A) : State A := ⟨-s.at_, s.hand, fun k => s.row (-k - 1)⟩

/-- **Backward in time is forward along the row the other way.** -/
theorem back_is_forward (s : State A) : mirror (zip (mirror s)) = unzip s := by
  obtain ⟨p, h, row⟩ := s
  simp only [mirror, zip, unzip]
  congr 1
  · ring
  · congr 1; ring
  · funext k
    by_cases hk : k = p - 1
    · subst hk
      rw [Function.update_self, show -(p - 1) - 1 = -p by ring, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne (by omega)]
      congr 1; ring

/-- **A tick makes no nodes.** Whatever is counted, hand and row together keep their total. -/
theorem keeps {M : Type*} [AddCommMonoid M] (count : Option A → M) (s : State A) (F : Finset ℤ) (h : s.at_ ∈ F) :
    count (zip s).hand + ∑ k ∈ F, count ((zip s).row k) = count s.hand + ∑ k ∈ F, count (s.row k) := by
  simp only [zip]
  rw [← add_sum_erase F _ h, ← add_sum_erase F (fun k => count (s.row k)) h, Function.update_self,
    sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
  exact add_left_comm _ _ _

/-- **From nothing comes a node and a hole.** -/
theorem pair (p : ℤ) (row : ℤ → Option A) :
    (zip ⟨p, none, row⟩).hand = row p ∧ (zip ⟨p, none, row⟩).row p = none := by simp [zip]

/-- **The farther, the faster.** One new node goes in at each `m`-th place. The node at `k` is moved once for each new node
before it. -/
theorem moved (m k : ℕ) : #{e ∈ range k | m ∣ e + 1} = k / m := Nat.card_multiples k m

end E8Transitions.ZipperToll
