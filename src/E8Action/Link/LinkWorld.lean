import E8Action.Link.FieldMoves
import E8Action.Link.OnePulse

/-!
# Charges and links in one pulse

`FieldMoves` says what Gauss allows for a change of the links. `OnePulse` has one pulse of one total. This module puts charges and links in one total, on any links and so on the twelve silent ones.

**A state** is the charge at each place and the whole number on each link. **The law of Gauss** at a place is the charge there, less what goes out of it by the links (`law`).

**Three kinds of terms** can be in the total (`Move`):
* a price, or a turn of the spin: nothing goes anywhere;
* a hop: one unit of charge goes along a link, and the link is written by one unit against the way;
* a round: the links change in a way that no place sees. The least on the silent links is a triangle (`FieldMoves.triangle_least`).

* `move_keeps`: each of them keeps the law at each place.
* `must_write`: **and a hop with no write does not.** So the coupling of matter to its links is no choice: a hop takes the phase of its link along. What is free is how strong each term is.
* `pulse_law`: **then the whole pulse keeps the law at each place, for all ticks and all orders.** The bill is kept too (`OnePulse.pulse_keeps`).

**Limits.** Finitely many states, so the numbers have a range (`E8Action.FiniteLink`). The signs of many carriers are part of the entries of the total and do not matter here.
-/

noncomputable section
open Finset Finsupp Matrix
open scoped Classical
namespace E8Action.LinkWorld
open FieldMoves OnePulse

variable {V E : Type} (src tgt : E → V)

/-- The charge at each place, and the number on each link. -/
abbrev World (V E : Type) := (V →₀ ℤ) × (E →₀ ℤ)

/-- **What Gauss reads at a place.** -/
def law (s : World V E) (v : V) : ℤ := s.1 v - out src tgt s.2 v

/-- A unit of charge goes along the dart `p`, and its link is written. -/
def hop (p : Dart E) (s : World V E) : World V E := (s.1 - single (FieldMoves.tail src tgt p) 1 + single (FieldMoves.head src tgt p) 1, s.2 - single p.1 (FieldMoves.sign p))

/-- What a term of the total can do. -/
inductive Move (s : World V E) : World V E → Prop
  | stay : Move s s
  | hop (p : Dart E) : Move s (hop src tgt p s)
  | round (g : E →₀ ℤ) (unseen : ∀ v, out src tgt g v = 0) : Move s (s.1, s.2 + g)

theorem hop_law (p : Dart E) (s : World V E) (v : V) : law src tgt (hop src tgt p s) v = law src tgt s v := by
  obtain ⟨e, d⟩ := p
  simp only [law, hop, out_sub, out_single, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  cases d <;> simp only [FieldMoves.tail, FieldMoves.head, FieldMoves.sign, Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> ring

/-- **Each term keeps the law.** -/
theorem move_keeps {s t : World V E} (h : Move src tgt s t) (v : V) : law src tgt t v = law src tgt s v := by
  cases h with
  | stay => rfl
  | hop p => exact hop_law src tgt p s v
  | round g unseen => simp only [law, out_add, unseen, add_zero]

/-- **A hop with no write breaks it**, if the link joins two places. -/
theorem must_write (p : Dart E) (two : FieldMoves.head src tgt p ≠ FieldMoves.tail src tgt p) (s : World V E) : law src tgt ((hop src tgt p s).1, s.2) (FieldMoves.tail src tgt p) ≠ law src tgt s (FieldMoves.tail src tgt p) := by
  simp [law, hop, two]

section Pulse
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A total that joins only states with the same reading commutes with this reading. -/
theorem reads_same {H : Matrix ι ι ℂ} {g : ι → ℂ} (h : ∀ i j, H i j ≠ 0 → g i = g j) : diagonal g * H = H * diagonal g := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases z : H i j = 0
  · simp [z]
  · rw [h i j z, mul_comm]

/-- **The pulse keeps the law at each place**, for any number of ticks. The states are named by `ι`, with any spin. -/
theorem pulse_law {H : Matrix ι ι ℂ} (state : ι → World V E) (terms : ∀ i j, H i j ≠ 0 → Move src tgt (state j) (state i)) (n : ℕ) {i j : ι} (go : (pulse H ^ n) i j ≠ 0) (v : V) :
    law src tgt (state i) v = law src tgt (state j) v := by
  let g : ι → ℂ := fun i => (law src tgt (state i) v : ℂ)
  have c : Commute (diagonal g) H := reads_same fun i j h => by simp only [g]; rw [move_keeps src tgt (terms i j h) v]
  have p : Commute (diagonal g) (pulse H ^ n) := (Commute.exp_right (c.smul_right (-Complex.I))).pow_right n
  have e := congrFun (congrFun p.eq i) j
  rw [diagonal_mul, mul_diagonal, mul_comm] at e
  have k : g i = g j := mul_left_cancel₀ go e
  exact_mod_cast (show ((law src tgt (state i) v : ℤ) : ℂ) = (law src tgt (state j) v : ℤ) from k)
end Pulse

end E8Action.LinkWorld
