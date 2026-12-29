import PersistenceMechanics.Room
import PersistenceMechanics.Distinguishability

/-!
# Which way time goes

A tick is the order of the states: this one, then the next. It has no way of its own. The update loses nothing and can be run back (`PMRequirements.bijective`, `Turning.flip_turn`). What has a way is **a reading of a system**, such as "alive" or "of this size". Many states of the whole have the same reading. The number of them is its room (`Room`), and the logarithm of the room is its entropy.

**1. The way is that of more entropy.**
* `odds`: the share of `A` that goes to `B` is `e^(S(B) − S(A))` times the share of `B` that goes to `A`. This is exact, for one tick and for each pair of readings that do not change if time is turned around. `forward_iff`: so it goes more from `A` to `B` than back exactly if `B` has more entropy.

**2. It is the same if time is run the other way.** `same_backward`: run the update back, and the share of `A` that goes to `B` is the same. So from a reading with little room both ways in time lead to more. **The step does not say which way is forward, and it does not matter.** What we call forward is the way in which the entropy goes up. This needs a start with little room. PM does not give one.

**3. Growth and decay.** Both go to more room (`Room.more_room_wins`). A part can go to less room only if the rest gains more: `paid_iff`. So to hold a part in one direction, or to build it up, costs room somewhere else for each step. This is a Toll, and what guides it is a Protocol. `unpaid_falls_back`: with nothing gained in the rest, the way back is the likely one.

**4. Not for ever in a finite whole.** `no_clock`: a finite whole that loses nothing comes back, so no reading of it goes up at each tick. A thing that grows, declines and is gone is a history of this kind.

**What this is not.** Entropy gives the direction and not the tick: ticks go on when the entropy stays (`steady_has_ticks`). And it belongs to a reading. A finer reading has less of it, and a reading that tells all states apart has none (`all_apart`).

**Premise for reading a share as a chance:** each state in the room is equally likely. No substrate is used.
-/

noncomputable section
namespace PersistenceMechanics.TimeDirection
open Finset Room

variable {S : Type*}

/-- The entropy of a reading: the logarithm of the number of states that have it. -/
def entropy (A : Finset S) : ℝ := Real.log A.card

section Ways
variable [DecidableEq S] {step back : S → S} (undo : ∀ x, back (step (back (step x))) = x) (twice : ∀ x, back (back x) = x)
  {A B : Finset S} (hA : ∀ x, back x ∈ A ↔ x ∈ A) (hB : ∀ x, back x ∈ B ↔ x ∈ B)
include undo twice hA hB

/-- **There and back differ by the entropy, and by nothing else.** -/
theorem odds (a : A.Nonempty) (b : B.Nonempty) : share step A B = Real.exp (entropy B - entropy A) * share step B A := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast a.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast b.card_pos
  have h := share_balance undo twice hA hB a b
  rw [entropy, entropy, Real.exp_sub, Real.exp_log hb, Real.exp_log ha, div_mul_eq_mul_div, eq_div_iff ha.ne', h, mul_comm]

/-- **Forward is the way of more entropy**, if there is any way between the two. -/
theorem forward_iff (some_ : (cross step A B).Nonempty) (b : B.Nonempty) : share step B A < share step A B ↔ entropy A < entropy B := by
  have a : A.Nonempty := some_.mono (filter_subset _ _)
  rw [more_room_wins undo twice hA hB some_ b, entropy, entropy, Real.log_lt_log_iff (by exact_mod_cast a.card_pos) (by exact_mod_cast b.card_pos)]
  exact Nat.cast_lt.symm

omit undo in
/-- **The other way in time it is the same.** `back ∘ step ∘ back` is the step run back. -/
theorem same_backward : share (fun x => back (step (back x))) A B = share step A B := by
  have : (cross (fun x => back (step (back x))) A B).card = (cross step A B).card := by
    refine card_nbij' back back ?_ ?_ (fun x _ => twice x) fun x _ => twice x
    · intro x hx
      simp only [cross, coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨(hA x).2 hx.1, (hB _).1 hx.2⟩
    · intro x hx
      simp only [cross, coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨(hA x).2 hx.1, by rw [twice]; exact (hB _).2 hx.2⟩
  rw [share, share, this]
end Ways

/-! ## A part and the rest -/

/-- The entropies of a part and of the rest add up, if each state of the one goes with each of the other. -/
theorem adds {T : Type*} {P : Finset S} {R : Finset T} (p : P.Nonempty) (r : R.Nonempty) : entropy (P ×ˢ R) = entropy P + entropy R := by
  rw [entropy, card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast p.card_pos.ne') (by exact_mod_cast r.card_pos.ne')]; rfl

/-- **A part can be held against its way if the rest pays.** -/
theorem paid_iff {T : Type*} {P P' : Finset S} {R R' : Finset T} (p : P.Nonempty) (p' : P'.Nonempty) (r : R.Nonempty) (r' : R'.Nonempty) :
    entropy (P ×ˢ R) < entropy (P' ×ˢ R') ↔ entropy P - entropy P' < entropy R' - entropy R := by
  rw [adds p r, adds p' r']; constructor <;> intro h <;> linarith

/-- With nothing gained in the rest, a part that goes to less room is more likely to go back. -/
theorem unpaid_falls_back {T : Type*} {P P' : Finset S} {R : Finset T} (p : P.Nonempty) (p' : P'.Nonempty) (r : R.Nonempty) (less : entropy P' < entropy P) :
    entropy (P' ×ˢ R) < entropy (P ×ˢ R) := by
  rw [adds p r, adds p' r]; linarith

/-! ## Not for ever -/

/-- **No reading of a finite whole goes up at each tick.** -/
theorem no_clock [Finite S] (step : S → S) (keep : Function.Injective step) (s : S) (reading : S → ℝ) : ¬ ∀ n, reading (step^[n] s) < reading (step^[n + 1] s) := by
  intro up
  obtain ⟨n, hn, e⟩ := Distinguishability.returns step keep s
  have := strictMono_nat_of_lt_succ (f := fun n => reading (step^[n] s)) up hn
  simp [e] at this

/-- **A tick needs no change of entropy**: here each tick is another state, and the room of the reading stays. -/
theorem steady_has_ticks : (∀ b : Bool, (!b) ≠ b) ∧ entropy (univ.image fun b : Bool => !b) = entropy (univ : Finset Bool) := by
  constructor
  · decide
  · rw [show (univ.image fun b : Bool => !b) = univ by decide]

/-- A reading that tells all states apart has no entropy. -/
theorem all_apart (s : S) : entropy {s} = 0 := by simp [entropy]

end PersistenceMechanics.TimeDirection
