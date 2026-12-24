import E8Transitions.Protocol
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The zipper: adding a node when each node knows only itself

`Protocol.no_bounded_addition`: no finite repair adds a node to a perfect lattice. `Protocol.one_on_ray`: an endless shift
along a ray does. Here is that shift as a local step. One displaced node is in hand. Each tick it takes the place of the
next node, which is then in hand. A site holds a node or is a hole.

**It runs.**
* `zip_bijective`: the step only swaps, so nothing is lost. It reads one site.
* `zip_run`: the row behind it is whole again. There is always one flaw, and it moves.
* `writes_iff`, `free_in_empty`: it writes only where two nodes differ. In empty space it runs forever and writes nothing.
* `moved`: with one new node in each `m` places, the node at the distance `k` has moved by `k/m`. This is Hubble's law.

**It meets a hole.**
* `zip_hole`: the hole is filled and the hand is empty.
* `no_quiet_heal`: the zipper cannot then vanish without a trace, or two histories would merge.
* `back_is_forward`: undone, a zipper is a zipper that runs the other way. So a start is a healing seen backward.

**A new node.**
* `keeps`, `pair`: a tick makes no nodes. A zipper that starts from nothing leaves a hole behind.
* `opens`: that hole is a gap, and every node beyond it has moved up by one.
* `no_silent_fill`, `fill`: the gap can be filled with a reference node only if a trace is given off. `fill_undone`: a trace
  that comes back opens the gap again.
* `trace_must_thin`: on average over many sites, growth lasts only if traces thin faster than matter.

A hole is not an empty node (`Hole.shows`). **Reading:** the average in the last item.
**Allowed, not forced:** that a zipper starts, along which ray, and how often. Empty space does not start one
by itself (`Hole.empty_opens_none`).
-/

namespace E8Transitions.Zipper
open Finset

variable {A : Type*}

/-- Where the zipper is, what it holds, and what each site of the row holds. `none` is a hole or an empty hand. -/
structure State (A : Type*) where
  at_ : ℤ
  hand : Option A
  row : ℤ → Option A

/-- One tick: swap the hand with this site and go on. -/
def zip (s : State A) : State A := ⟨s.at_ + 1, s.row s.at_, Function.update s.row s.at_ s.hand⟩

/-- The tick undone. -/
def unzip (s : State A) : State A :=
  ⟨s.at_ - 1, s.row (s.at_ - 1), Function.update s.row (s.at_ - 1) s.hand⟩

/-- **Nothing is lost.** -/
theorem zip_bijective : Function.Bijective (zip (A := A)) :=
  Function.bijective_iff_has_inverse.2 ⟨unzip, fun s => by simp [zip, unzip], fun s => by simp [zip, unzip]⟩

/-- **The zipper runs and leaves a whole row behind it.** -/
theorem zip_run (new : Option A) (row : ℤ → Option A) (n : ℕ) :
    zip^[n + 1] ⟨0, new, row⟩ =
      ⟨n + 1, row n, fun k => if k = 0 then new else if 0 < k ∧ k ≤ n then row (k - 1) else row k⟩ := by
  induction n with
  | zero =>
    simp only [zip, Function.iterate_succ_apply, Function.iterate_zero, id, Nat.cast_zero, zero_add]
    congr 1
    funext k
    by_cases h : k = 0
    · subst h; simp
    · have : ¬ (0 < k ∧ k ≤ 0) := by omega
      simp [h, this]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [zip]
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

/-- **At a hole the hand comes out empty.** Every site up to the hole is then filled. -/
theorem zip_hole (new : A) (row : ℤ → Option A) (n : ℕ) (hole : row n = none)
    (full : ∀ k : ℤ, 0 ≤ k → k < n → row k ≠ none) :
    (zip^[n + 1] ⟨0, some new, row⟩).hand = none ∧
      ∀ k : ℤ, 0 ≤ k → k ≤ n → (zip^[n + 1] ⟨0, some new, row⟩).row k ≠ none := by
  rw [zip_run]
  refine ⟨hole, fun k h0 h1 => ?_⟩
  by_cases k0 : k = 0
  · simp [k0]
  · have h2 : 0 < k ∧ k ≤ (n : ℤ) := by omega
    simpa [k0, h2] using full (k - 1) (by omega) (by omega)

/-- **No quiet healing.** Let an empty hand pass without changing the row, and let a full hand fill a hole and go on empty.
Then two different histories end in the same state. -/
theorem no_quiet_heal (step : State A → State A) (a : A)
    (idle : ∀ (p : ℤ) (row : ℤ → Option A), step ⟨p, none, row⟩ = ⟨p + 1, none, row⟩)
    (fill : ∀ (p : ℤ) (row : ℤ → Option A), row p = none →
      step ⟨p, some a, row⟩ = ⟨p + 1, none, Function.update row p (some a)⟩) : ¬ Function.Injective step := by
  intro h
  have e := h ((fill 0 (fun _ => none) rfl).trans
    (idle 0 (Function.update (fun _ => none) 0 (some a))).symm)
  exact Option.some_ne_none a (congrArg State.hand e)

/-! ## What it writes -/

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

/-! ## A gap and its filling -/

/-- **A gap opens** and the nodes beyond it move up by one. -/
theorem opens (row : ℤ → Option A) (n : ℕ) :
    (zip^[n + 1] ⟨0, none, row⟩).row 0 = none ∧
      ∀ k : ℤ, 0 < k → k ≤ n → (zip^[n + 1] ⟨0, none, row⟩).row k = row (k - 1) := by
  rw [zip_run]
  refine ⟨by simp, fun k h0 h1 => ?_⟩
  have : k ≠ 0 := h0.ne'
  simp [this, h0, h1]

/-- **A gap cannot be filled in silence.** -/
theorem no_silent_fill (step : Option A → Option A) (r : A) (gap : step none = some r)
    (keep : step (some r) = some r) : ¬ Function.Injective step := fun h =>
  Option.some_ne_none r (h (keep.trans gap.symm))

section Fill
variable [DecidableEq A] (r : A)

/-- A site and whether a trace is there. The fill swaps "gap, no trace" with "reference node, trace". -/
def fill : Equiv.Perm (Option A × Bool) := Equiv.swap (none, false) (some r, true)

theorem fill_gap : fill r (none, false) = (some r, true) := Equiv.swap_apply_left _ _

/-- **A returning trace opens the gap again.** -/
theorem fill_undone : fill r (some r, true) = (none, false) := Equiv.swap_apply_right _ _

/-- Every node without a trace is left alone. -/
theorem fill_rest {x : Option A} (h : x ≠ none) : fill r (x, false) = (x, false) :=
  Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp)

end Fill

/-- **The steady state.** Volume grows by the net fill, `3H = c (1 - τ)`. Traces are made at that rate and thin as `a⁻ʷ`. -/
theorem trace_must_thin {c H τ w : ℝ} (hw : 0 < w) (hH : H ≠ 0) (grow : 3 * H = c * (1 - τ))
    (steady : c * (1 - τ) = w * H * τ) : τ = 3 / w ∧ 3 * H = c * (1 - 3 / w) := by
  have : τ = 3 / w := by
    rw [eq_div_iff hw.ne']
    apply mul_left_cancel₀ hH
    linear_combination -steady - grow
  exact ⟨this, by rw [← this]; exact grow⟩

/-- **A trace that thins like matter stops the growth.** No steady rate but zero is left. -/
theorem matter_trace_stops {c H τ : ℝ} (grow : 3 * H = c * (1 - τ)) (steady : c * (1 - τ) = 3 * H * τ) : H = 0 := by
  by_contra hH
  have h := (trace_must_thin (by norm_num) hH grow steady).2
  norm_num at h
  exact hH h

/-- **A trace that thins like light leaves a quarter of it.** -/
theorem light_trace_grows {c H τ : ℝ} (hH : H ≠ 0) (grow : 3 * H = c * (1 - τ))
    (steady : c * (1 - τ) = 4 * H * τ) : 3 * H = c / 4 := by
  have h := (trace_must_thin (by norm_num) hH grow steady).2
  linear_combination h

end E8Transitions.Zipper
