import PersistenceMechanics.Growth

/-!
# Any growth rule, made reversible with one bit

Let `g` be a rule that loses nothing (it is injective) but only grows. Alone it breaks Causality: some states have
no state before them, and `Growth.nonshrinking_returns` rules it out. One extra bit repairs it.

`turn g` acts on a state with a direction bit. Forward it applies `g`. Backward it undoes `g`. Where there is
nothing left to undo it turns to forward.

* `turn_bijective`, `requirements`: this keeps all three requirements of PM, for every such `g`.
* `flip_turn`: flipping the bit runs the update backward. The bit is the direction of time.
* `turns_in_time`, `stays_forward`: if `g` always adds size, every history turns once and grows ever after.
* `grows`: so its size passes every bound. No start has to be given from outside.
* `persists`, `six_roles`: it persists and has the six roles, if its region may grow. `leaves`: it leaves every fixed
  region, so its Capacity has to grow with it.

PM allows this for every `g`. It does not choose `g`, so it does not set a rate.
-/

noncomputable section
namespace PersistenceMechanics.Turning
open Filter Requirements

variable {S : Type*} (g : S → S)

open Classical in
/-- Forward: apply `g`. Backward: undo `g`, and turn where that is not possible. -/
def turn (x : S × Bool) : S × Bool :=
  if x.2 then (g x.1, true) else if h : ∃ y, g y = x.1 then (h.choose, false) else (x.1, true)

/-- Reverse the direction. -/
def flip (x : S × Bool) : S × Bool := (x.1, !x.2)

theorem turn_forward (x : S) : turn g (x, true) = (g x, true) := by simp [turn]

variable {g}

theorem turn_back (hg : Function.Injective g) (y : S) : turn g (g y, false) = (y, false) := by
  have h : ∃ z, g z = g y := ⟨y, rfl⟩
  simp only [turn, Bool.false_eq_true, ite_false, dite_eq_left h]
  rw [hg h.choose_spec]

theorem turn_here {x : S} (h : ¬ ∃ y, g y = x) : turn g (x, false) = (x, true) := by
  simp [turn, h]

/-- **The bit is the direction of time.** Flip, step, flip, step: back where it started. -/
theorem flip_turn (hg : Function.Injective g) (x : S × Bool) : flip (turn g (flip (turn g x))) = x := by
  obtain ⟨x, b⟩ := x
  cases b
  · by_cases h : ∃ y, g y = x
    · obtain ⟨y, rfl⟩ := h
      rw [turn_back hg]; simp only [flip, Bool.not_false, turn_forward, Bool.not_true]
    · rw [turn_here h]; simp only [flip, Bool.not_true, turn_here h]
  · rw [turn_forward]; simp only [flip, Bool.not_true, turn_back hg, Bool.not_false]

/-- **Reversible, for every growth rule that loses nothing.** -/
theorem turn_bijective (hg : Function.Injective g) : Function.Bijective (turn g) := by
  have ff (x : S × Bool) : flip (flip x) = x := by simp [flip]
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => flip (turn g (flip x)), flip_turn hg, fun x => ?_⟩
  have := flip_turn hg (flip x)
  rw [← ff (turn g (flip (turn g (flip x)))), this, ff]

/-- **It keeps PM's three requirements.** The cost is the cost of the state. The bit is free. -/
def requirements (hg : Function.Injective g) (cost : S → ℝ) (fin : ∀ c, {s | cost s ≤ c}.Finite) :
    PMRequirements (S × Bool) where
  step := turn g
  cost x := cost x.1
  finiteness c := ((fin c).prod Set.finite_univ).subset fun _ hx => ⟨hx, Set.mem_univ _⟩
  conservation := (turn_bijective hg).1
  causality := (turn_bijective hg).2

/-- Once forward, always forward. -/
theorem stays_forward (x : S) (n : ℕ) : (turn g)^[n] (x, true) = (g^[n] x, true) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, turn_forward, Function.iterate_succ_apply']

/-- **Every history turns.** If `g` always adds size, a shrinking state turns forward before it has taken more ticks
than its size plus one. -/
theorem turns_in_time (hg : Function.Injective g) (size : S → ℕ) (more : ∀ x, size x < size (g x)) (x : S) :
    ∃ n ≤ size x + 1, ∃ y, (turn g)^[n] (x, false) = (y, true) := by
  induction hs : size x using Nat.strong_induction_on generalizing x with
  | _ s ih =>
    by_cases h : ∃ y, g y = x
    · obtain ⟨y, rfl⟩ := h
      obtain ⟨n, hn, z, hz⟩ := ih (size y) (hs ▸ more y) y rfl
      refine ⟨n + 1, by have := more y; omega, z, ?_⟩
      rw [Function.iterate_succ_apply, turn_back hg, hz]
    · exact ⟨1, by omega, x, turn_here h⟩

theorem size_runs (size : S → ℕ) (more : ∀ x, size x < size (g x)) (x : S) (n : ℕ) : n ≤ size (g^[n] x) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (more _))

/-- **Every history ends up growing without bound.** -/
theorem grows (hg : Function.Injective g) (size : S → ℕ) (more : ∀ x, size x < size (g x)) (x : S × Bool) :
    Tendsto (fun n => size ((turn g)^[n] x).1) atTop atTop := by
  have forward (y : S) : Tendsto (fun n => size ((turn g)^[n] (y, true)).1) atTop atTop :=
    tendsto_atTop_mono (fun n => by rw [stays_forward]; exact size_runs size more y n) tendsto_id
  obtain ⟨x, b⟩ := x
  cases b
  · obtain ⟨m, -, y, hy⟩ := turns_in_time hg size more x
    refine (tendsto_add_atTop_iff_nat m).mp ((forward y).congr fun n => ?_)
    rw [Function.iterate_add_apply, hy]
  · exact forward x

/-! ## The six roles of a growing system -/

/-- A growing system never stands still. -/
theorem moves (hg : Function.Injective g) (size : S → ℕ) (more : ∀ x, size x < size (g x)) (x : S × Bool) :
    turn g x ≠ x := by
  have ne (y : S) : g y ≠ y := fun h => by have := more y; rw [h] at this; exact this.false
  obtain ⟨x, b⟩ := x
  cases b
  · by_cases h : ∃ y, g y = x
    · obtain ⟨y, rfl⟩ := h
      rw [turn_back hg]
      exact fun h => ne y (congrArg Prod.fst h).symm
    · rw [turn_here h]; simp
  · rw [turn_forward]
    exact fun h => ne x (congrArg Prod.fst h)

/-- **It persists**, if its region may grow with it: it can always be told from every other start and from its last
state (`Distinguishability.Persists`). -/
theorem persists (hg : Function.Injective g) (size : S → ℕ) (more : ∀ x, size x < size (g x)) (x : S × Bool) :
    Distinguishability.Persists (fun _ => True) (turn g) x := by
  intro b _ hb c y hy
  obtain ⟨t, rfl⟩ := (Distinguishability.reached_iff _ _ _ _).mp hy
  cases c
  · trivial
  · exact fun h => hb (((turn_bijective hg).1.iterate t) h).symm
  · exact moves hg size more _

/-- **It has the six roles** of every persisting system, two for each requirement. -/
theorem six_roles (hg : Function.Injective g) (size : S → ℕ) (more : ∀ x, size x < size (g x)) (x b : S × Bool)
    (hb : b ≠ x) : ∃ safe : Completeness.Constraint → (S × Bool) × (S × Bool) → Prop,
      (∀ c, Completeness.Provides (Distinguishability.twin (turn g) x b)
        (Distinguishability.Apart (fun _ => True) (turn g) c) (safe c)) ∧
      ∀ c, Completeness.Defends (Distinguishability.twin (turn g) x b) (safe c) :=
  (Distinguishability.persists_iff_six _ _ _).mp (persists hg size more x) b trivial hb

/-- **It leaves every fixed region.** So its Capacity has to grow too. -/
theorem leaves (hg : Function.Injective g) (size : S → ℕ) (more : ∀ x, size x < size (g x)) (x : S × Bool)
    (c : ℕ) : ∃ n, c < size ((turn g)^[n] x).1 :=
  ((grows hg size more x).eventually_gt_atTop c).exists

end PersistenceMechanics.Turning
