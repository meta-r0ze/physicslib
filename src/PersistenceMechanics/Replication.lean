import PersistenceMechanics.ReversibleEncoding
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic

/-!
# What a second system needs

The paper calls replication "Protocol-mediated write of Map onto fresh Capacity". Here are the parts that need no substrate.

**The write.**
* `Routed`: an update in which each cell reads one cell. Moves of cells, and changes of a cell by itself, are such updates, and so is every sequence of them (`routed_comp`).
* `routed_cannot_copy`: **no such update can keep a value in one cell and put it into another.** A write needs an update in which one cell reads two.
* `write`: one update of that kind is enough. It is reversible and copies onto a blank cell (`write_blank`).
* `unknown_state`: a state of amplitudes is another matter. An update that keeps overlaps copies two states only if they are the same or at a right angle. So a known Map can be copied and an unknown state can only be moved.

**The number.**
* `shift_keeps_number`: let the sum of the steps be kept, and let this stay true if all steps change by one common step. Then as many nodes come out as go in. **A step that all share is no difference (Closure), so a kept sum allows no new node.**

**The difference.**
* `alone`: if states are differences, one node alone has one state only. It cannot tell a tick from the next. So the smallest thing that can persist in this reading is a relation of two.
* `born_alike`: a new node at the address of an old one adds no new difference. It is there only when it differs.

No substrate is assumed.
-/

namespace PersistenceMechanics.Replication

variable {X A : Type*}

/-- Each cell reads one cell. -/
def Routed (step : (X → A) → X → A) : Prop := ∃ (e : Equiv.Perm X) (g : X → A → A), ∀ s x, step s x = g x (s (e x))

theorem routed_comp {f h : (X → A) → X → A} (hf : Routed f) (hh : Routed h) : Routed (f ∘ h) := by
  obtain ⟨e, g, a⟩ := hf
  obtain ⟨e', g', b⟩ := hh
  exact ⟨e.trans e', fun x => g x ∘ g' (e x), fun s x => by simp [a, b]⟩

/-- **No copy without a cell that reads two.** The cell `p` holds `m`, and all other cells are as in `s`. -/
theorem routed_cannot_copy [DecidableEq X] [Nontrivial A] {step : (X → A) → X → A} (h : Routed step) (s : X → A) {p q : X} (ne : p ≠ q) :
    ¬ ∀ m, step (Function.update s p m) p = m ∧ step (Function.update s p m) q = m := by
  obtain ⟨e, g, a⟩ := h
  intro c
  obtain ⟨m, m', hm⟩ := exists_pair_ne A
  have key : ∀ x, e x ≠ p → step (Function.update s p m) x = step (Function.update s p m') x := fun x hx => by
    rw [a, a, Function.update_of_ne hx, Function.update_of_ne hx]
  by_cases hp : e p = p
  · have hq : e q ≠ p := fun w => ne (e.injective (hp.trans w.symm))
    have := key q hq
    rw [(c m).2, (c m').2] at this
    exact hm this
  · have := key p hp
    rw [(c m).1, (c m').1] at this
    exact hm this

/-- The least update that writes: the second cell reads both. -/
def write (A : Type*) [AddGroup A] : Equiv.Perm (A × A) where
  toFun s := (s.1, s.2 + s.1)
  invFun s := (s.1, s.2 - s.1)
  left_inv s := by simp
  right_inv s := by simp

theorem write_blank [AddGroup A] (m : A) : write A (m, 0) = (m, m) := by simp [write]

open Matrix in
/-- **Unknown amplitudes cannot be copied.** `z` is the overlap of the two states. -/
theorem unknown_state {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix (n × n) (n × n) ℂ) (hU : Uᴴ * U = 1) (v w b : n → ℂ) (hb : star b ⬝ᵥ b = 1)
    (hv : U *ᵥ (fun p => v p.1 * b p.2) = fun p => v p.1 * v p.2) (hw : U *ᵥ (fun p => w p.1 * b p.2) = fun p => w p.1 * w p.2) : star v ⬝ᵥ w = 0 ∨ star v ⬝ᵥ w = 1 := by
  have split (a c a' c' : n → ℂ) : star (fun p : n × n => a p.1 * c p.2) ⬝ᵥ (fun p : n × n => a' p.1 * c' p.2) = (star a ⬝ᵥ a') * (star c ⬝ᵥ c') := by
    simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, Pi.star_apply, star_mul']
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have k : star (U *ᵥ fun p : n × n => v p.1 * b p.2) ⬝ᵥ (U *ᵥ fun p : n × n => w p.1 * b p.2) = star (fun p : n × n => v p.1 * b p.2) ⬝ᵥ fun p : n × n => w p.1 * b p.2 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  rw [hv, hw, split, split, hb, mul_one] at k
  have : (star v ⬝ᵥ w) * (star v ⬝ᵥ w - 1) = 0 := by linear_combination k
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

/-- **A kept sum with no preferred common step keeps the number.** -/
theorem shift_keeps_number {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] {L L' : List G} {w : G} (hw : w ≠ 0) (h : L.sum = L'.sum) (h' : (L.map (· + w)).sum = (L'.map (· + w)).sum) :
    L.length = L'.length := by
  have e (M : List G) : (M.map (· + w)).sum = M.sum + M.length • w := by
    induction M with
    | nil => simp
    | cons a M ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons, succ_nsmul]; abel
  rw [e, e, h] at h'
  have k := add_left_cancel h'
  have inj (a b : ℕ) (ab : a < b) (z : a • w = b • w) : False := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt ab
    rw [add_assoc, add_nsmul, left_eq_add] at z
    exact hw (IsAddTorsionFree.nsmul_right_injective (Nat.succ_ne_zero c) (by simpa using z))
  rcases lt_trichotomy L.length L'.length with a | a | a
  · exact (inj _ _ a k).elim
  · exact a
  · exact (inj _ _ a k.symm).elim

/-- **One node alone has no difference**, whatever its address does. -/
theorem alone {ι G : Type*} [Subsingleton ι] [AddGroup G] (o : ι) (x y : ι → G) : (fun i => x i - x o) = fun i => y i - y o := by
  funext i; rw [Subsingleton.elim i o, sub_self, sub_self]

/-- **A new node at an old address adds no difference.** All differences of the larger collection are differences of the old one. -/
theorem born_alike {ι G : Type*} [AddGroup G] (x : ι → G) (o : ι) (i j : Option ι) : ∃ a b : ι, (i.elim (x o) x) - (j.elim (x o) x) = x a - x b :=
  ⟨i.elim o id, j.elim o id, by cases i <;> cases j <;> rfl⟩

end PersistenceMechanics.Replication
