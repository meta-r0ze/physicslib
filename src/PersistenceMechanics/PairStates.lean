import Mathlib.Tactic

/-!
# Pair states of two parts

Two parts, each with `k` internal states, have `k²` pair states. If the parts are identical, an
exchange of the two acts on the pair states; its two eigenspaces are the symmetric states,
`(k+1).choose 2 = k(k+1)/2`, and the antisymmetric states, `k.choose 2 = k(k−1)/2`
(`symmetric_add_antisymmetric`: together `k²`). A rule that lets only one exchange class persist
(identical fermions: antisymmetric in the labels that the pair does not otherwise separate) keeps
that many states; unlike parts keep all `k²`.

Instances: PMAtoms `IsospinLedger` (two nucleons in one link, `k = 2` spin states: like `1`,
unlike `4`), PMAtoms `HundRule` (same-spin electrons never coincide). Generic: `k` and which class
persists are inputs.
-/

namespace PersistenceMechanics.PairStates

/-- Pair states of two unlike parts with `k` states each. -/
def unlikeStates (k : ℕ) : ℕ := k * k

/-- Symmetric pair states of two identical parts. -/
def symmetricStates (k : ℕ) : ℕ := (k + 1).choose 2

/-- Antisymmetric pair states of two identical parts. -/
def antisymmetricStates (k : ℕ) : ℕ := k.choose 2

/-- Antisymmetric states of `n` identical parts with `k` states each: no two parts share a
state, so a state is a choice of `n` of the `k`. -/
def exclusiveStates (k n : ℕ) : ℕ := k.choose n

/-- For two parts this is the antisymmetric pair count. -/
theorem exclusive_two (k : ℕ) : exclusiveStates k 2 = antisymmetricStates k := rfl

/-- **The two exchange classes split the `k²` pair states.** -/
theorem symmetric_add_antisymmetric (k : ℕ) :
    symmetricStates k + antisymmetricStates k = unlikeStates k := by
  unfold symmetricStates antisymmetricStates unlikeStates
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_succ_succ n 1, Nat.choose_one_right,
      Nat.choose_one_right] at *
    nlinarith [ih]

/-- Antisymmetric states in closed form. -/
theorem antisymmetricStates_eq (k : ℕ) : antisymmetricStates k = k * (k - 1) / 2 := by
  unfold antisymmetricStates; exact Nat.choose_two_right k

/-- Symmetric states in closed form. -/
theorem symmetricStates_eq (k : ℕ) : symmetricStates k = (k + 1) * k / 2 := by
  unfold symmetricStates; rw [Nat.choose_two_right]; simp

/-- Two-state parts (spin): `1` antisymmetric, `3` symmetric, `4` unlike. -/
theorem two_states : antisymmetricStates 2 = 1 ∧ symmetricStates 2 = 3 ∧ unlikeStates 2 = 4 := by
  decide

/-- Six-state parts (spin × three labels): `15` antisymmetric, `21` symmetric, `36` unlike. -/
theorem six_states : antisymmetricStates 6 = 15 ∧ symmetricStates 6 = 21 ∧ unlikeStates 6 = 36 := by
  decide

end PersistenceMechanics.PairStates
