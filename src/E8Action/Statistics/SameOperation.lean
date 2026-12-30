import E8Action.Statistics.SlotExchange
import Mathlib.Tactic

/-!
# Does an operation stay the same when a second carrier is there?

Two carriers can move in one bank of slots in more than one way, and each way is the same for one carrier by itself:

| The rule for two | What it does | Is it still the same operation? |
| --- | --- | --- |
| Each moves as if alone | The parts that would meet in one slot cancel | Yes |
| A full slot blocks (`RegisterHamiltonian.hop`) | The parts that would meet are cut off | **No** (`blocking_fails`) |
| One root event moves the whole bank (`WholeBank.whole`) | Both turn, or neither | **No**, for quarter turns (`WholeBank.turns_fail`, on the roots of E8) |

**The test.** Let there be two ways to write one operation: for one carrier they give the same. They should give the same when a second carrier is there. `Keeps` says this for the moves from slot to slot. It holds no sign, and it does not say that the two are independent.

* `shape`: a move then takes a full slot to an empty one, and changes no other. `past`: **to pass a full slot is minus to go by way of it.**
* `minus`: **two carriers that change places through an empty slot get the factor `−1`.** With the blocking rule it is `+1` (`SlotExchange.triangle`).
* `kept`: there is such a rule, here for three slots. So nothing is asked for that can not be.

**What is left.** The premise is now: *what an operation does to one carrier fixes what it is*. The machine has all relabelings of slots, and these keep the test by themselves. It has no rule yet for their coherent sums on two carriers, and the two that are written down fail. **That a record persists does not give the premise**: the rule for the whole bank holds a record of two carriers too (`WholeBank.common`). `Keeps` is asked for all moves between slots of one bank, as `RegisterHamiltonian` takes them, and not only for those that root turns give. For the root turns see `RootMeet.bank_sign`.

**Which register holds the sign?** A slot is full or empty, and `both x y` has no order. So the sign is no content of the two slots. It has to be in the amplitude, or in a register that a move writes.
-/
noncomputable section
namespace E8Action.SameOperation
open Matrix IndependentRegisters RegisterHamiltonian SlotExchange CoherentPreparation

section
variable {X b : Type} [Fintype X] [DecidableEq X] [Fintype b] [DecidableEq b]

/-- Moves `h i j` (from the slot `j` to the slot `i`) for any number of carriers. -/
structure Keeps (h : X → X → Matrix (Configuration X b) (Configuration X b) ℂ) : Prop where
  /-- To stay in a slot counts if it is full. -/
  count : ∀ i, h i i = number i
  /-- The other bank is not touched. -/
  apart : ∀ i j q r k, q (.inr k) ≠ r (.inr k) → h i j q r = 0
  /-- One move after another, less the other order, is what it is for one carrier. -/
  law : ∀ i j k l, h i j * h k l - h k l * h i j =
    (if j = k then h i l else 0) - (if l = i then h k j else 0)

variable {h : X → X → Matrix (Configuration X b) (Configuration X b) ℂ}

/-- What a count says about the two ends of a move. -/
theorem ends (H : Keeps h) (i j k : X) (q r : Configuration X b) :
    ((if q (.inl k) then (1:ℂ) else 0) - (if r (.inl k) then 1 else 0)) * h i j q r =
      ((if k = i then 1 else 0) - (if j = k then 1 else 0)) * h i j q r := by
  have e := congrFun (congrFun (H.law k k i j) q) r
  rw [H.count] at e
  simp only [number, Matrix.sub_apply, diagonal_mul, mul_diagonal] at e
  by_cases a : k = i <;> by_cases c : j = k
  · subst a; subst c; simp only [ite_true, sub_self] at e ⊢; linear_combination e
  · subst a; simp only [ite_true, c, ite_false, Matrix.zero_apply] at e ⊢; linear_combination e
  · subst c; simp only [ite_true, a, ite_false, Matrix.zero_apply] at e ⊢; linear_combination e
  · simp only [a, c, ite_false, Matrix.zero_apply] at e ⊢; linear_combination e

/-- **A move goes from a full slot to an empty one and changes no other.** This is not put in. -/
theorem shape (H : Keeps h) {i j : X} (ij : i ≠ j) {q r : Configuration X b} (n : h i j q r ≠ 0) :
    q (.inl i) = true ∧ r (.inl i) = false ∧ q (.inl j) = false ∧ r (.inl j) = true ∧
    (∀ k, k ≠ i → k ≠ j → q (.inl k) = r (.inl k)) ∧ ∀ k, q (.inr k) = r (.inr k) := by
  have e (k) := mul_right_cancel₀ n (ends H i j k q r)
  have a := e i
  have c := e j
  simp only [ite_true, ij.symm, ite_false] at a c
  refine ⟨?_, ?_, ?_, ?_, fun k ki kj => ?_, fun k => by_contra fun t => n (H.apart i j q r k t)⟩
  · revert a; cases q (.inl i) <;> cases r (.inl i) <;> norm_num
  · revert a; cases q (.inl i) <;> cases r (.inl i) <;> norm_num
  · revert c; cases q (.inl j) <;> cases r (.inl j) <;> norm_num
  · revert c; cases q (.inl j) <;> cases r (.inl j) <;> norm_num
  · have d := e k
    simp only [ki, Ne.symm kj, ite_false] at d
    revert d; cases q (.inl k) <;> cases r (.inl k) <;> norm_num

/-- The only place that a second carrier at `y` lets a move come from. -/
theorem source (H : Keeps h) {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) {s : Configuration X b}
    (n : h y x (both y z) s ≠ 0) : s = both x z := by
  obtain ⟨_, a, _, c, d, f⟩ := shape H xy.symm n
  funext k
  rcases k with k | k
  · by_cases u : k = y
    · subst u; rw [a]; simp [both, xy.symm, yz]
    by_cases v : k = x
    · subst v; rw [c]; simp [both]
    rw [← d k u v]; simp [both, u, v]
  · rw [← f k]; rfl

theorem there_and_back (H : Keeps h) {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    h y x (both y z) (both x z) * h x y (both x z) (both y z) = 1 := by
  have e := congrFun (congrFun (H.law y x x y) (both y z)) (both y z)
  simp only [ite_true, H.count, Matrix.sub_apply, Matrix.mul_apply] at e
  rw [Finset.sum_eq_single (both x z) (fun s _ t => by
      rw [show h y x (both y z) s = 0 from by_contra fun n => t (source H xy yz xz n), zero_mul])
      (by simp),
    Finset.sum_eq_zero (fun s _ => by
      rw [show h x y (both y z) s = 0 from by_contra fun n => by
        have := (shape H xy n).1
        simp [both, xy, xz] at this, zero_mul])] at e
  simpa [number, both, xy, xz] using e

/-- **To pass a full slot is minus to go by way of it.** -/
theorem past (H : Keeps h) {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    h z x (both z y) (both x y) = -(h y x (both y z) (both x z) * h z y (both z x) (both y x)) := by
  have e := congrFun (congrFun (H.law z y y x) (both z y)) (both x y)
  simp only [ite_true, xz, ite_false, Matrix.sub_apply, Matrix.mul_apply] at e
  rw [Finset.sum_eq_zero (fun s _ => by
      rw [show h y x s (both x y) = 0 from by_contra fun n => by
        have := (shape H xy.symm n).2.1
        simp [both] at this, mul_zero]),
    Finset.sum_eq_single (both x z) (fun s _ t => by
      rw [unordered z y, show h y x (both y z) s = 0 from by_contra fun n => t (source H xy yz xz n), zero_mul])
      (by simp), zero_sub] at e
  have t : (0 : Matrix (Configuration X b) (Configuration X b) ℂ) (both z y) (both x y) = 0 := rfl
  rw [t, sub_zero] at e
  rw [← e, unordered z y, unordered x z, unordered y x]

/-- **Two carriers that change places through an empty slot get the factor `−1`.** -/
theorem minus (H : Keeps h) {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    h z x (both z y) (both x y) * h x y (both x z) (both z y) * h y z (both x y) (both x z) = -1 := by
  have a := there_and_back H xy yz xz
  have c := there_and_back H yz xz.symm xy.symm
  rw [past H xy yz xz, unordered z y, unordered x z, unordered x y]
  rw [unordered x z] at a
  linear_combination (-(h z y (both z x) (both y x)) * h y z (both y x) (both z x)) * a - c

/-- **The rule that only blocks a full slot does not keep the operations.** -/
theorem blocking_fails {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    ¬ Keeps (hop : X → X → Matrix (Configuration X Unit) (Configuration X Unit) ℂ) := fun H => by
  have a := minus H xy yz xz
  rw [triangle xy xz yz] at a
  norm_num at a

end

/-! ## There is one that keeps them -/

abbrev Cell := Configuration (Fin 3) Empty

/-- The number of full slots before `i`. -/
def before (i : Fin 3) (q : Cell) : ℕ := (Finset.univ.filter fun k : Fin 3 => k < i ∧ q (.inl k) = true).card

def signed (i j : Fin 3) : Matrix Cell Cell ℤ := fun q r =>
  if r (.inl j) = true ∧ q (.inl i) = true ∧ (∀ k, q (.inl k) = if k = i then true else if k = j then false else r (.inl k))
    ∧ (i = j ∨ r (.inl i) = false)
  then (-1)^(before i q + before j r) else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem signed_law : ∀ i j k l, signed i j * signed k l - signed k l * signed i j =
    (if j = k then signed i l else 0) - (if l = i then signed k j else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem signed_count : ∀ i, signed i i = diagonal (fun q => if q (.inl i) then 1 else 0) := by
  decide +kernel

/-- **With signs all operations are kept.** -/
theorem kept : Keeps fun i j => (signed i j).map (Int.cast : ℤ → ℂ) where
  count i := by
    rw [signed_count]; ext q r; by_cases e : q = r
    · subst e; simp [number]
    · simp [number, e]
  apart _ _ _ _ k := k.elim
  law i j k l := by
    have e := congrArg (fun M : Matrix Cell Cell ℤ => M.map (Int.castRingHom ℂ)) (signed_law i j k l)
    simp only [Matrix.map_sub _ (map_sub (Int.castRingHom ℂ)), Matrix.map_mul] at e
    refine e.trans ?_
    split_ifs <;> simp

end E8Action.SameOperation
