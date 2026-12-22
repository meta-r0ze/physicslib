import PersistenceMechanics.PillarSufficiency
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# One definition of persistence, and where the three constraints come from

`Completeness` proves that every constraint takes two roles, but it takes the list of three constraints
as given. This module replaces the list by one definition: **a system persists while it can be told
apart**. The paper says what it must be told apart from: its environment, noise, and something static.

An occurrence of a system has three coordinates: which system, which start, which tick. Two different
occurrences differ in at least one (`differ_somewhere`), so there are three ways to be confused.

| Coordinate | Told apart means | Constraint |
|---|---|---|
| which system | the state is inside the system's region | Finiteness, as a boundary |
| which start | two starts never merge | Conservation (`starts_apart_iff`: an injective update) |
| which tick | the next state is a different one | Causality |

`persists_iff_six` then gives the six roles from the one definition. `each_alone_fails` shows that no
coordinate is covered by the other two.

`returns`: a finite region with an update that keeps starts apart brings every state back. So a finite,
conserving system has a cycle, and its ticks are told apart only within that cycle. The need for a
refresh is therefore a consequence and not a further assumption.

Not derived: that the region is finite. Being told apart from an environment only needs something
outside. Bounded resources stay a separate statement of the paper's Finiteness.
-/
namespace PersistenceMechanics.Distinguishability
open Completeness Function

/-- One appearance of a system: which one, from which start, at which tick. -/
@[ext] structure Occurrence (Name Start : Type*) where
  name : Name
  start : Start
  tick : ℕ

/-- **No fourth coordinate.** Different occurrences differ in name, start or tick. -/
theorem differ_somewhere {Name Start : Type*} (a b : Occurrence Name Start) :
    a ≠ b ↔ a.name ≠ b.name ∨ a.start ≠ b.start ∨ a.tick ≠ b.tick := by
  rw [Ne, Occurrence.ext_iff]
  tauto

variable {State : Type*}

/-- What it means for the pair (this run, a run from another start) to be told apart now. -/
def Apart (inside : State → Prop) (step : State → State) : Constraint → State × State → Prop
  | .finiteness, x => inside x.1
  | .conservation, x => x.1 ≠ x.2
  | .causality, x => step x.1 ≠ x.1

/-- Two runs of the same update, from two starts. -/
def twin (step : State → State) (a b : State) : System (State × State) Unit :=
  ⟨(a, b), fun _ x => (step x.1, step x.2)⟩

/-- **Persistence, in one definition**: from its start and against every other start in the region, the
system can be told apart at every tick. -/
def Persists (inside : State → Prop) (step : State → State) (a : State) : Prop :=
  ∀ b, inside b → b ≠ a → ∀ c, Always (twin step a b) (Apart inside step c)

theorem reached_iff (step : State → State) (a b : State) (x : State × State) :
    Reached (twin step a b) x ↔ ∃ t, x = (step^[t] a, step^[t] b) := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨0, rfl⟩
    | step d _ ih =>
      obtain ⟨t, rfl⟩ := ih
      exact ⟨t + 1, by simp only [twin, iterate_succ_apply']⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | zero => exact .start
    | succ t ih =>
      simp only [iterate_succ_apply']
      exact .step () ih

/-- **The six roles from one definition.** -/
theorem persists_iff_six (inside : State → Prop) (step : State → State) (a : State) :
    Persists inside step a ↔ ∀ b, inside b → b ≠ a →
      ∃ safe : Constraint → State × State → Prop,
        (∀ c, Provides (twin step a b) (Apart inside step c) (safe c)) ∧
          ∀ c, Defends (twin step a b) (safe c) :=
  forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    Completeness.persists_iff_six _ _

/-- **Telling starts apart is Conservation**: no two starts ever merge exactly when the update is
injective. -/
theorem starts_apart_iff (step : State → State) :
    (∀ a b, a ≠ b → ∀ t, step^[t] a ≠ step^[t] b) ↔ Injective step := by
  constructor
  · intro h a b hab
    by_contra hn
    exact h a b hn 1 hab
  · intro h a b hn t ht
    exact hn (h.iterate t ht)

/-- **A finite, conserving system returns.** Every state comes back after a positive number of ticks. -/
theorem returns [Finite State] (step : State → State) (h : Injective step) (a : State) :
    ∃ n, 0 < n ∧ step^[n] a = a :=
  Function.mem_periodicPts.mp (h.mem_periodicPts a)

/-- So no such system can tell all its ticks apart. -/
theorem ticks_repeat [Finite State] (step : State → State) (h : Injective step) (a : State) :
    ¬ Injective fun t : ℕ => step^[t] a := by
  obtain ⟨n, hn, hr⟩ := returns step h a
  intro hi
  exact hn.ne' (hi (a₁ := n) (a₂ := 0) hr)

/-- **No coordinate is covered by the other two.** For each one there is a region, an update and two
starts for which only that one is lost. -/
theorem each_alone_fails (c : Constraint) :
    ∃ (inside : Fin 4 → Prop) (step : Fin 4 → Fin 4) (a b : Fin 4), a ≠ b ∧ inside a ∧ inside b ∧
      ∀ k, Always (twin step a b) (Apart inside step k) ↔ k ≠ c := by
  have key (inside : Fin 4 → Prop) (step : Fin 4 → Fin 4) (a b : Fin 4) (k : Constraint) :
      Always (twin step a b) (Apart inside step k) ↔
        ∀ t, Apart inside step k (step^[t] a, step^[t] b) := by
    simp only [Always, reached_iff]
    exact ⟨fun h t => h _ ⟨t, rfl⟩, by rintro h _ ⟨t, rfl⟩; exact h t⟩
  have iter (step : Fin 4 → Fin 4) (Q : Fin 4 × Fin 4 → Prop) (a b : Fin 4) (h0 : Q (a, b))
      (hs : ∀ x, Q x → Q (step x.1, step x.2)) : ∀ t, Q (step^[t] a, step^[t] b) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => simp only [iterate_succ_apply']; exact hs _ ih
  cases c
  · -- the run leaves the region `{0, 1}` of the 4-cycle
    refine ⟨(· < 2), (· + 1), 0, 1, by decide, by decide, by decide, fun k => ?_⟩
    rw [key]
    cases k
    · exact iff_of_false (fun h => absurd (h 2) (by simp [Apart])) (by simp)
    · exact iff_of_true (iter _ (fun x => x.1 ≠ x.2) 0 1 (by decide) (by decide)) (by simp)
    · exact iff_of_true (iter _ (fun x => x.1 + 1 ≠ x.1) 0 1 (by decide) (by decide)) (by simp)
  · -- 0 and 1 merge onto the 2-cycle `{2, 3}`
    refine ⟨fun _ => True, ![2, 2, 3, 2], 0, 1, by decide, trivial, trivial, fun k => ?_⟩
    rw [key]
    cases k
    · exact iff_of_true (fun _ => trivial) (by simp)
    · exact iff_of_false (fun h => h 1 (by simp)) (by simp)
    · exact iff_of_true (iter _ (fun x => ![2, 2, 3, 2] x.1 ≠ x.1) 0 1 (by decide) (by decide))
        (by simp)
  · -- nothing happens
    refine ⟨fun _ => True, id, 0, 1, by decide, trivial, trivial, fun k => ?_⟩
    rw [key]
    cases k
    · exact iff_of_true (fun _ => trivial) (by simp)
    · exact iff_of_true (iter _ (fun x => x.1 ≠ x.2) 0 1 (by decide) (by decide)) (by simp)
    · exact iff_of_false (fun h => h 0 rfl) (by simp)

end PersistenceMechanics.Distinguishability
