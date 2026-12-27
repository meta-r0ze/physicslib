import E8Action.FiniteLink
import E8Action.PortRegister
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Charge as what a place holds too much

`FiniteLink`: a link holds a fixed number `N` of units, some at one end and the rest at the other. `E8Transitions.FiniteWorld.place_stores` adds up what a place holds. This module drops the charge as a thing of its own and asks how far the units alone go. **It is a model. `E8Constants.StockCharge` and `SlotMoves` say what of it E8 has.**

**1. Charge.**

| Statement | Lean |
| --- | --- |
| What a place holds, less `3N`, is what Gauss reads. This holds for each share, so Gauss is no law here, and only a way to count | `surplus` |
| A closed world is neutral, and holds `3N` units for each place | `closed_neutral` |
| A unit that goes to the other end of its link takes one from the place and gives one to the next | `unit_moves`, `move_fits` |
| **The same move makes a pair** out of a neutral world, and takes it away again. So a hop and the birth of a pair are one act, and nothing here tells them apart or forbids one of them | `pair_made` |

**2. Which shares are there?**
* `shares`: the shares of `T` units among six ways are counted by the coefficient of `z^T` in `(1 + z + … + z^N)⁶`. `counts`: for `N = 2` and `T = 5, 6, 7` they are `126, 141, 126`, and for `N = 1` and `T = 2, 3, 4` they are `15, 20, 15`.
* One unit for each link: `neutral_extends`: **each of the 20 neutral shares belongs to a world that is neutral everywhere.** `charged_extends`: each of the 15 shares with one unit more belongs to a world with the opposite charge next to it. This needs two kinds of places that each hop exchanges.
* **The way of a hop is not in the shares** (`histories`): a state of all links has one history for each way that holds a unit. This is `PortRegister.field_blind` again. With one unit for each link a charge `+1` has four, so four levels more are needed at a place and not six. `counts`: that makes 60 pairs of a share and a way. If the charge is only the surplus and a schedule says which link moves, no way has to be held.

**3. One unit on each link.** Each link points one way. `ways`: a place with the surplus `Q` has `3 + Q` ways to give a unit and `3 − Q` ways to take one. A neutral place holds three.

**4. The square.** Four links that go round can all turn. This changes no charge (`reverse_gauss`), loses nothing (`reverse_back`), and needs no charge at all. **It is an act of the field alone.**
* `squares_turn`: there are neutral worlds in which squares turn. `even_stuck`: in a world with the same share at each place none does.
* The price `q n²/2` is one number for all these states, so it does nothing. The hop and the square do.
* `reads_four`: for each `N` a square has to look at **all four** links.
* `need_order`: two squares with a common link do not commute, so a tick must say which is first. `apart_commute`: with no common link they do. On three axes each link is in four squares, so one sweep of all squares takes four rounds or more.

**5. Finite updates.** `no_shift`: no finite register has a unitary that raises a number by one at each state. So the hop and the square of `WholeRate` can not be taken over as they are. `cut_step`: **cut to the states that fit, each has a rule that loses nothing and keeps Gauss.** It is an exponential, and it has a time `θ` that is free.

**Premises.** Three axes, `N` units on each link, and that they are held at the ends. `N` has no value here.
-/

noncomputable section
open Finset Matrix
namespace E8Action.UnitStock
open JointStep PortRegister

variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

/-- On each link: how many of its units are at its start. -/
abbrev Units (X : Type*) := Fin 3 → X → ℤ

/-- Each link has `N` units. -/
def Fits (N : ℤ) (u : Units X) : Prop := ∀ j x, 0 ≤ u j x ∧ u j x ≤ N

/-- The units of the link along the way `a` that are held at the place `x`. -/
def held (N : ℤ) (u : Units X) (x : X) (a : Way) : ℤ := if a.2 then u a.1 x else N - u a.1 (x - d a.1)

/-- All units held at a place. -/
def stock (N : ℤ) (u : Units X) (x : X) : ℤ := ∑ a, held d N u x a

/-! ## Charge as surplus -/

omit [DecidableEq X] in
/-- **What a place holds above `3N` is what Gauss reads.** -/
theorem surplus (N : ℤ) (u : Units X) (x : X) : stock d N u x - 3 * N = WholeRate.out d u x := by
  simp only [stock, held, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, WholeRate.out, Fin.sum_univ_three]; ring

omit [DecidableEq X] in
/-- **A closed world is neutral**, for each allocation, and its stock is `3N` for each place. -/
theorem closed_neutral [Fintype X] (N : ℤ) (u : Units X) : ∑ x, (stock d N u x - 3 * N) = 0 ∧ ∑ x, stock d N u x = 3 * N * Fintype.card X := by
  have z : ∑ x, WholeRate.out d u x = 0 := by
    simp only [WholeRate.out]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.subRight (d j)) (u j)).symm
  have a : ∑ x, (stock d N u x - 3 * N) = 0 := by simp only [surplus, z]
  refine ⟨a, ?_⟩
  rw [sum_sub_distrib, sub_eq_zero] at a
  rw [a]; simp [mul_comm]

/-- **One unit goes to the other end of its link.** The place loses one, the next place gains one, and no other place sees it. -/
theorem unit_moves (N : ℤ) (a : Way) (x y : X) (u : Units X) : stock d N (writes d a x u) y = stock d N u y + ((if y = x + hop d a then 1 else 0) - if y = x then 1 else 0) := by
  have := writes_gauss d a x y u
  have s1 := surplus d N (writes d a x u) y
  have s2 := surplus d N u y
  linarith

/-- It can be done exactly if the place holds a unit there. -/
theorem move_fits {N : ℤ} {u : Units X} (h : Fits N u) (a : Way) (x : X) : Fits N (writes d a x u) ↔ 1 ≤ held d N u x a := by
  obtain ⟨i, b⟩ := a
  cases b
  · simp only [held, Bool.false_eq_true, ite_false]
    constructor
    · intro k; have := (k i (x - d i)).2
      simp only [writes, Bool.false_eq_true, ite_false, and_self, ite_true] at this; omega
    · intro k j y; have := h j y
      simp only [writes, Bool.false_eq_true, ite_false]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; omega
      · omega
  · simp only [held, ite_true]
    constructor
    · intro k; have := (k i x).1
      simp only [writes, ite_true, WholeRate.carry, and_self] at this; omega
    · intro k j y; have := h j y
      simp only [writes, ite_true, WholeRate.carry]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; omega
      · omega

/-! ## One unit on each link -/

omit [DecidableEq X] in
theorem held_bit {u : Units X} (h : Fits 1 u) (x : X) (a : Way) : held d 1 u x a = 0 ∨ held d 1 u x a = 1 := by
  unfold held; split_ifs
  · have := h a.1 x; omega
  · have := h a.1 (x - d a.1); omega

omit [DecidableEq X] in
/-- **The open ways.** With one unit on each link a place with the surplus `Q` has `3 + Q` ways to give a unit and `3 − Q` ways to take one. -/
theorem ways {u : Units X} (h : Fits 1 u) (x : X) : ((univ.filter fun a => held d 1 u x a = 1).card : ℤ) = 3 + WholeRate.out d u x ∧ ((univ.filter fun a => held d 1 u x a = 0).card : ℤ) = 3 - WholeRate.out d u x := by
  have s := surplus d 1 u x
  have a : ((univ.filter fun a => held d 1 u x a = 1).card : ℤ) = stock d 1 u x := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun a _ => ?_
    rcases held_bit d h x a with k | k <;> simp [k]
  have b : ((univ.filter fun a => held d 1 u x a = 0).card : ℤ) = ∑ a, (1 - held d 1 u x a) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun a _ => ?_
    rcases held_bit d h x a with k | k <;> simp [k]
  rw [sum_sub_distrib] at b
  simp only [sum_const, card_univ, show Fintype.card Way = 6 by decide, nsmul_eq_mul] at b
  change _ = _ - stock d 1 u x at b
  constructor <;> push_cast at * <;> linarith

/-! ## Which local shares belong to a world -/

/-- A world made from what one place holds: an axis with one of its two units goes straight on, the others turn at each hop. -/
def spread (e : X → Bool) (x₀ : X) (S : Way → Bool) : Units X := fun j x => if S (j, true) = S (j, false) then (if (e x = e x₀) = (S (j, true) = true) then 1 else 0) else if S (j, true) then 1 else 0

omit [DecidableEq X] in
/-- **Each neutral share belongs to a world that is neutral everywhere**, if the places fall into two kinds that each hop exchanges. -/
theorem neutral_extends {e : X → Bool} (he : ∀ x j, e (x + d j) = !e x) (x₀ : X) {S : Way → Bool} (three : (univ.filter fun a => S a = true).card = 3) :
    Fits 1 (spread e x₀ S) ∧ (∀ a, held d 1 (spread e x₀ S) x₀ a = if S a then 1 else 0) ∧ ∀ x, WholeRate.out d (spread e x₀ S) x = 0 := by
  have back (x : X) (j : Fin 3) : e (x - d j) = !e x := by have := he (x - d j) j; rw [sub_add_cancel] at this; rw [this, Bool.not_not]
  refine ⟨fun j x => by unfold spread; split_ifs <;> simp, fun a => ?_, fun x => ?_⟩
  · obtain ⟨j, b⟩ := a
    cases b <;> simp only [held, spread, back] <;> cases S (j, true) <;> cases S (j, false) <;> cases e x₀ <;> simp
  · have each (j : Fin 3) : spread e x₀ S j x - spread e x₀ S j (x - d j) = (if e x = e x₀ then 1 else -1) * ((if S (j, true) then 1 else 0) + (if S (j, false) then 1 else 0) - 1) := by
      simp only [spread, back]; cases S (j, true) <;> cases S (j, false) <;> cases e x <;> cases e x₀ <;> simp
    have c : ∑ j : Fin 3, ((if S (j, true) then (1 : ℤ) else 0) + (if S (j, false) then 1 else 0) - 1) = 0 := by
      have : ((univ.filter fun a => S a = true).card : ℤ) = 3 := by exact_mod_cast three
      rw [card_filter] at this; push_cast at this
      rw [Fintype.sum_prod_type] at this
      simp only [Fintype.sum_bool] at this
      rw [sum_sub_distrib, this]; simp
    rw [WholeRate.out, sum_congr rfl fun j _ => each j, ← mul_sum, c, mul_zero]

/-- **A pair out of nothing.** In a neutral world move one unit: the place that gives it has the surplus `−1`, the next one has `1`, and all others stay neutral. Move it back and the pair is gone. -/
theorem pair_made {N : ℤ} {u : Units X} (h : Fits N u) (zero : ∀ x, WholeRate.out d u x = 0) (x : X) (a : Way) (has : 1 ≤ held d N u x a) :
    Fits N (writes d a x u) ∧ (∀ y, WholeRate.out d (writes d a x u) y = (if y = x + hop d a then 1 else 0) - if y = x then 1 else 0) ∧ writes d (JointStep.flip a) (x + hop d a) (writes d a x u) = u :=
  ⟨(move_fits d h a x).2 has, fun y => by rw [writes_gauss, zero, zero_add], writes_back d a x u⟩

/-- What a place holds after a unit has come to it along the way `a`. -/
theorem held_after (hd : ∀ j, d j ≠ 0) (N : ℤ) (u : Units X) (x : X) (a b : Way) : held d N (writes d (JointStep.flip a) (x + hop d a) u) x b = held d N u x b + if b = a then 1 else 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have := hd i
  have := hd j
  by_cases e : j = i
  · subst e; cases p <;> cases q <;> simp [held, writes, JointStep.flip, hop, WholeRate.carry, sub_eq_add_neg, *] <;> try ring
  · cases p <;> cases q <;> simp [held, writes, JointStep.flip, hop, WholeRate.carry, e]

/-- **Each share of a positive unit belongs to a world** with its opposite next to it, and neutral elsewhere. Any of its four units can be the one that came. -/
theorem charged_extends {e : X → Bool} (he : ∀ x j, e (x + d j) = !e x) (x₀ : X) {S : Way → Bool} (four : (univ.filter fun a => S a = true).card = 4) {a : Way} (ha : S a = true) :
    ∃ u : Units X, Fits 1 u ∧ (∀ b, held d 1 u x₀ b = if S b then 1 else 0) ∧ ∀ y, WholeRate.out d u y = (if y = x₀ then 1 else 0) - if y = x₀ + hop d a then 1 else 0 := by
  have n0 (j : Fin 3) : d j ≠ 0 := fun k => by have := he x₀ j; rw [k, add_zero] at this; cases e x₀ <;> simp at this
  let S' : Way → Bool := fun b => S b && decide (b ≠ a)
  have three : (univ.filter fun b => S' b = true).card = 3 := by
    have : (univ.filter fun b => S' b = true) = (univ.filter fun b => S b = true).erase a := by ext b; simp [S', and_comm]
    rw [this, card_erase_of_mem (by simp [ha]), four]
  obtain ⟨f, h, z⟩ := neutral_extends d he x₀ three
  have g (b : Way) := held_after d n0 1 (spread e x₀ S') x₀ a b
  have back : x₀ + hop d a + hop d (JointStep.flip a) = x₀ := by rw [hop_flip, add_neg_cancel_right]
  refine ⟨writes d (JointStep.flip a) (x₀ + hop d a) (spread e x₀ S'), ?_, fun b => ?_, fun y => ?_⟩
  · intro j y
    have other : 1 ≤ held d 1 (spread e x₀ S') (x₀ + hop d a) (JointStep.flip a) := by
      have k := h a
      rw [show S' a = false by simp [S']] at k
      simp only [Bool.false_eq_true, ite_false] at k
      clear g back three h
      obtain ⟨i, p⟩ := a
      cases p
      · simp only [held, JointStep.flip, hop, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, ← sub_eq_add_neg] at k ⊢; omega
      · simp only [held, JointStep.flip, hop, Bool.false_eq_true, ite_false, Bool.not_true, ite_true, add_sub_cancel_right] at k ⊢; omega
    exact (move_fits d f _ _).2 other j y
  · rw [g, h]
    by_cases q : b = a
    · subst q; simp [S', ha]
    · simp [S', q]
  · rw [writes_gauss, z, zero_add, back]

/-! ## How many local shares there are -/

open Polynomial in
/-- **The count.** The shares of the total `T` among six ways with `0, …, N` each are counted by the coefficient of `z^T` in `(1 + z + … + z^N)⁶`. -/
theorem shares (N : ℕ) : ∑ s ∈ Fintype.piFinset fun _ : Way => range (N + 1), (Polynomial.X : ℕ[X]) ^ ∑ a, s a = (∑ k ∈ range (N + 1), Polynomial.X ^ k) ^ 6 := by
  have := prod_univ_sum (fun _ : Way => range (N + 1)) fun _ k => (Polynomial.X : ℕ[X]) ^ k
  rw [prod_const, card_univ, show Fintype.card Way = 6 by decide] at this
  rw [this]
  exact sum_congr rfl fun s _ => (prod_pow_eq_pow_sum _ _ _).symm

/-- How many shares have the total `T`. -/
def count (N T : ℕ) : ℕ := (univ.filter fun s : Fin 6 → Fin (N + 1) => ∑ a, (s a : ℕ) = T).card

/-- Shares with a way that holds a unit: what the charge and the way it came by can be after a hop. -/
def arrivals (N T : ℕ) : ℕ := (univ.filter fun s : (Fin 6 → Fin (N + 1)) × Fin 6 => ∑ a, (s.1 a : ℕ) = T ∧ 0 < s.1 s.2).card

theorem counts : (count 2 5, count 2 6, count 2 7) = (126, 141, 126) ∧ (count 1 2, count 1 3, count 1 4) = (15, 20, 15) ∧ arrivals 1 4 = 60 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The shares do not tell the way.** Each place where a charge ends has as many histories as ways that hold a unit, and all have this one state of all links after the hop. -/
theorem histories {N : ℤ} {u : Units X} (h : Fits N u) (x : X) (a : Way) (has : 1 ≤ held d N u x a) : Fits N (writes d a x u) ∧ writes d (JointStep.flip a) (x + hop d a) (writes d a x u) = u :=
  ⟨(move_fits d h a x).2 has, writes_back d a x u⟩

/-! ## The square -/

/-- The four links go round: the unit of each is at its rear end. -/
def Round (i j : Fin 3) (x : X) (u : Units X) : Prop := u i x = 1 ∧ u j (x + d i) = 1 ∧ u i (x + d j) = 0 ∧ u j x = 0

/-- The other way round. -/
def Back (i j : Fin 3) (x : X) (u : Units X) : Prop := u i x = 0 ∧ u j (x + d i) = 0 ∧ u i (x + d j) = 1 ∧ u j x = 1

instance (i j : Fin 3) (x : X) (u : Units X) : Decidable (Round d i j x u) := inferInstanceAs (Decidable (_ ∧ _))
instance (i j : Fin 3) (x : X) (u : Units X) : Decidable (Back d i j x u) := inferInstanceAs (Decidable (_ ∧ _))

/-- **Turn the square round** if its four links go round, and do nothing if not. -/
def reverse (i j : Fin 3) (x : X) (u : Units X) : Units X := if Round d i j x u then WholeRate.loop d i j x (-1) u else if Back d i j x u then WholeRate.loop d i j x 1 u else u

/-- It changes no charge. -/
theorem reverse_gauss (i j : Fin 3) (x : X) (u : Units X) : WholeRate.out d (reverse d i j x u) = WholeRate.out d u := by
  unfold reverse; split_ifs
  · exact WholeRate.loop_gauss d i j x _ u
  · exact WholeRate.loop_gauss d i j x _ u
  · rfl

omit [DecidableEq X] in
theorem not_both {i j : Fin 3} {x : X} {u : Units X} (h : Round d i j x u) : ¬Back d i j x u := fun k => by have := h.1; have := k.1; omega

/-- What a turn does to the four links, if they are four. -/
theorem loop_at {i j : Fin 3} (ij : i ≠ j) (hi : d i ≠ 0) (hj : d j ≠ 0) (x : X) (m : ℤ) (u : Units X) :
    WholeRate.loop d i j x m u i x = u i x + m ∧ WholeRate.loop d i j x m u j (x + d i) = u j (x + d i) + m ∧ WholeRate.loop d i j x m u i (x + d j) = u i (x + d j) - m ∧ WholeRate.loop d i j x m u j x = u j x - m := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [WholeRate.loop, ij, ij.symm, hi, hj, sub_eq_add_neg]

theorem loop_undo (i j : Fin 3) (x : X) (m : ℤ) (u : Units X) : WholeRate.loop d i j x (-m) (WholeRate.loop d i j x m u) = u := by
  funext l y; simp only [WholeRate.loop]; ring

/-- **It loses nothing, and it is its own inverse.** -/
theorem reverse_back {i j : Fin 3} (ij : i ≠ j) (hi : d i ≠ 0) (hj : d j ≠ 0) (x : X) (u : Units X) : reverse d i j x (reverse d i j x u) = u := by
  by_cases r : Round d i j x u
  · have e : reverse d i j x u = WholeRate.loop d i j x (-1) u := ite_eq_left r
    obtain ⟨a, b, c, f⟩ := loop_at d ij hi hj x (-1) u
    have k : Back d i j x (WholeRate.loop d i j x (-1) u) := by obtain ⟨p, q, s, t⟩ := r; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have n : ¬Round d i j x (WholeRate.loop d i j x (-1) u) := fun z => not_both d z k
    rw [e, reverse, ite_eq_right n, ite_eq_left k]
    simpa using loop_undo d i j x (-1) u
  · by_cases k : Back d i j x u
    · have e : reverse d i j x u = WholeRate.loop d i j x 1 u := by rw [reverse, ite_eq_right r, ite_eq_left k]
      obtain ⟨a, b, c, f⟩ := loop_at d ij hi hj x 1 u
      have k : Round d i j x (WholeRate.loop d i j x 1 u) := by obtain ⟨p, q, s, t⟩ := k; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      rw [e, reverse, ite_eq_left k]
      exact loop_undo d i j x 1 u
    · have e : reverse d i j x u = u := by rw [reverse, ite_eq_right r, ite_eq_right k]
      rw [e, e]

/-- **A square has to read all four links**, for each number `N` of units: the turn fits exactly if there is room on each of them. -/
theorem reads_four {N : ℤ} {u : Units X} (h : Fits N u) {i j : Fin 3} (ij : i ≠ j) (hi : d i ≠ 0) (hj : d j ≠ 0) (x : X) :
    Fits N (WholeRate.loop d i j x (-1) u) ↔ 1 ≤ u i x ∧ 1 ≤ u j (x + d i) ∧ u i (x + d j) ≤ N - 1 ∧ u j x ≤ N - 1 := by
  obtain ⟨a, b, c, f⟩ := loop_at d ij hi hj x (-1) u
  constructor
  · intro k
    have := (k i x).1; have := (k j (x + d i)).1; have := (k i (x + d j)).2; have := (k j x).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨p, q, r, s⟩ l y
    have k := h l y
    by_cases e1 : l = i ∧ y = x
    · obtain ⟨rfl, rfl⟩ := e1; omega
    by_cases e2 : l = j ∧ y = x + d i
    · obtain ⟨rfl, rfl⟩ := e2; omega
    by_cases e3 : l = i ∧ y = x + d j
    · obtain ⟨rfl, rfl⟩ := e3; omega
    by_cases e4 : l = j ∧ y = x
    · obtain ⟨rfl, rfl⟩ := e4; omega
    simp only [WholeRate.loop, e1, e2, e3, e4, ite_false]; omega

/-- **One unit: a world with the same share at each place is stuck.** No square of it goes round. -/
theorem even_stuck (c : Fin 3 → ℤ) (i j : Fin 3) (x : X) : reverse d i j x (fun l _ => c l) = fun l _ => c l := by
  have a : ¬Round d i j x (fun l _ => c l) := fun h => by have := h.1; have := h.2.2.1; dsimp only at *; omega
  have b : ¬Back d i j x (fun l _ => c l) := fun h => by have := h.1; have := h.2.2.1; dsimp only at *; omega
  rw [reverse, ite_eq_right a, ite_eq_right b]

/-- **And there are neutral worlds in which squares turn**, at each place of one kind. -/
theorem squares_turn {e : X → Bool} (he : ∀ x j, e (x + d j) = !e x) (x : X) :
    ∃ u : Units X, Fits 1 u ∧ (∀ y, WholeRate.out d u y = 0) ∧ Round d 0 1 x u ∧ reverse d 0 1 x u ≠ u := by
  let S : Way → Bool := fun a => a = (0, true) ∨ a = (0, false) ∨ a = (2, true)
  obtain ⟨f, -, z⟩ := neutral_extends d he x (S := S) (by decide)
  have r : Round d 0 1 x (spread e x S) := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [spread, S, he]
  refine ⟨_, f, z, r, fun h => ?_⟩
  have n0 (j : Fin 3) : d j ≠ 0 := fun k => by have := he x j; rw [k, add_zero] at this; cases e x <;> simp at this
  have := (loop_at d (show (0 : Fin 3) ≠ 1 by decide) (n0 0) (n0 1) x (-1) (spread e x S)).1
  rw [show WholeRate.loop d 0 1 x (-1) (spread e x S) = reverse d 0 1 x (spread e x S) from (ite_eq_left r).symm, h] at this
  omega

/-- **Two squares with no common link can turn in any order.** -/
theorem apart_commute {i j k l : Fin 3} {x y : X}
    (one : ∀ m u, (Round d k l y (WholeRate.loop d i j x m u) ↔ Round d k l y u) ∧ (Back d k l y (WholeRate.loop d i j x m u) ↔ Back d k l y u))
    (two : ∀ m u, (Round d i j x (WholeRate.loop d k l y m u) ↔ Round d i j x u) ∧ (Back d i j x (WholeRate.loop d k l y m u) ↔ Back d i j x u)) (u : Units X) :
    reverse d i j x (reverse d k l y u) = reverse d k l y (reverse d i j x u) := by
  have sw (m n : ℤ) : WholeRate.loop d i j x m (WholeRate.loop d k l y n u) = WholeRate.loop d k l y n (WholeRate.loop d i j x m u) := by funext p q; simp only [WholeRate.loop]; ring
  by_cases a : Round d i j x u <;> by_cases b : Back d i j x u <;> by_cases c : Round d k l y u <;> by_cases f : Back d k l y u <;>
    simp only [reverse, a, b, c, f, (one _ _).1, (one _ _).2, (two _ _).1, (two _ _).2, ite_true, ite_false, sw]

/-- **Two squares with a common link can not.** So they need an order. -/
theorem need_order : ∃ u : Units (ZMod 3 × ZMod 3), Fits 1 u ∧ let d : Fin 3 → ZMod 3 × ZMod 3 := ![(1, 0), (0, 1), (1, 1)]
    reverse d 0 1 (0, 0) (reverse d 0 1 (1, 0) u) ≠ reverse d 0 1 (1, 0) (reverse d 0 1 (0, 0) u) := by
  refine ⟨fun j x => if (j = 0 ∧ x = (0, 0)) ∨ (j = 1 ∧ x = (1, 0)) ∨ (j = 0 ∧ x = (1, 1)) then 1 else 0, fun j x => by dsimp only; split_ifs <;> simp, ?_⟩
  intro d h
  have := congrFun (congrFun h 0) (0, 0)
  revert this; decide +kernel

/-! ## Finite updates of amplitudes -/

/-- **No finite register has a number that a unitary raises by one at each state.** The sum of the diagonal forbids it. -/
theorem no_shift {S : Type*} [Fintype S] [DecidableEq S] (U M : Matrix S S ℂ) (hU : U * Uᴴ = 1) (h : Uᴴ * M * U = M + 1) : IsEmpty S := by
  have t := congrArg trace h
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_add, trace_one] at t
  have : (Fintype.card S : ℂ) = 0 := by linear_combination -t
  exact Fintype.card_eq_zero_iff.1 (by exact_mod_cast this)

/-- The two directions of a step, as a table on the states that there are. -/
def both {S : Type*} (R : S → S → Prop) [DecidableRel R] : Matrix S S ℂ := of fun s t => if R s t ∨ R t s then 1 else 0

open scoped Matrix.Norms.Operator in
/-- **Each step has a finite rule that loses nothing.** Let the step join some states of a finite register, and let no step change the reading `g`. Then for each time `θ` the exponential of the table is unitary, and it goes only between states with one reading. With `R` the hop or the turn of a square, cut to the states that fit, `g` is what Gauss reads. -/
theorem cut_step {S : Type*} [Fintype S] [DecidableEq S] (R : S → S → Prop) [DecidableRel R] {G : Type*} [DecidableEq G] (g : S → G) (keeps : ∀ s t, R s t → g s = g t) (θ : ℝ) :
    let U := NormedSpace.exp ((Complex.I * θ) • both R); U * Uᴴ = 1 ∧ ∀ s t, g s ≠ g t → U s t = 0 := by
  intro U
  have herm : (both R)ᴴ = both R := by
    ext s t; simp only [both, conjTranspose_apply, of_apply, or_comm]; split_ifs <;> simp
  constructor
  · have : Uᴴ = NormedSpace.exp (-((Complex.I * θ) • both R)) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, herm]; congr 1; simp
    have c : Commute ((Complex.I * θ) • both R) (-((Complex.I * θ) • both R)) := (Commute.refl ((Complex.I * θ) • both R)).neg_right
    rw [this, ← Matrix.exp_add_of_commute _ _ c, add_neg_cancel, NormedSpace.exp_zero]
  · intro s t ne
    let D : Matrix S S ℂ := diagonal fun r => if g r = g s then 1 else 0
    have c : Commute D ((Complex.I * θ) • both R) := by
      refine Commute.smul_right ?_ _
      ext a b
      simp only [D, diagonal_mul, mul_diagonal, both, of_apply]
      by_cases r : R a b ∨ R b a
      · have : g a = g b := r.elim (keeps a b) fun k => (keeps b a k).symm
        simp only [this, r, ite_true, mul_one, one_mul]
      · simp only [r, ite_false, mul_zero, zero_mul]
    have := congrFun (congrFun (c.exp_right).eq s) t
    simp only [D, diagonal_mul, mul_diagonal] at this
    simpa only [ite_true, one_mul, Ne.symm ne, ite_false, mul_zero] using this

end E8Action.UnitStock
