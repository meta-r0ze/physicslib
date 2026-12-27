import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# One pulse for a pair

A root of E8 exchanges carriers, and a quarter of a turn of it splits a carrier into two places (`Machine.CarrierRootGate`). This is a rule for one carrier. What does it do to two?

| Reading | Ties carriers that were apart? | Lean |
| --- | --- | --- |
| Each carrier turns by itself, by any tables, and they may change places | No | `each_alone`, `exchanged` |
| A turn of one carrier with a condition on the other | Yes | `condition_ties` |
| One pulse of the exchange of both, `(1 + i R ⊗ S)/√2` | Yes | `pulse_ties` |

So with the first reading **no chain of pulses makes a condition**, also with amplitudes. `E8Action.SlotMoves.two_even` says this without amplitudes.

**The two readings agree on one carrier and differ on two.** The machine routes all carriers by one relabelling (`NativeCarrierState.tick`), and its pulse is given for one carrier only. Which of the two holds for a full place is not in the repo. The one pulse for the pair ties them, but it does not ask what is there: it still acts on each pair alike. It is no condition by itself.
-/

noncomputable section
open Matrix
namespace E8Action.JointPulse

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- The amplitude of two carriers is a product: each has a state of its own. -/
def Apart (ψ : Matrix a b ℂ) : Prop := ∀ i j k l, ψ i k * ψ j l = ψ i l * ψ j k

omit [DecidableEq a] [DecidableEq b] in
/-- **Each carrier by itself** keeps it, for all tables `U` and `V`. -/
theorem each_alone (U : Matrix a a ℂ) (V : Matrix b b ℂ) {ψ : Matrix a b ℂ} (h : Apart ψ) : Apart (U * ψ * Vᵀ) := by
  intro i j k l
  have e (p : a) (q : b) : (U * ψ * Vᵀ) p q = ∑ y, ∑ x, U p x * ψ x y * V q y := by simp only [mul_apply, transpose_apply, Finset.sum_mul]
  have two (p r : a) (q s : b) : (U * ψ * Vᵀ) p q * (U * ψ * Vᵀ) r s = ∑ y, ∑ x, ∑ y', ∑ x', U p x * U r x' * V q y * V s y' * (ψ x y * ψ x' y') := by
    rw [e, e, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ => by ring
  rw [two, two]
  calc _ = ∑ y, ∑ x, ∑ y', ∑ x', U i x * U j x' * V k y * V l y' * (ψ x y' * ψ x' y) := by simp only [h _ _ _ _]
    _ = ∑ x, ∑ y', ∑ x', ∑ y, U i x * U j x' * V k y * V l y' * (ψ x y' * ψ x' y) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y' _ => Finset.sum_comm
    _ = ∑ y', ∑ x, ∑ y, ∑ x', U i x * U j x' * V l y' * V k y * (ψ x y' * ψ x' y) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ => by ring

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
/-- So does the exchange of the two. -/
theorem exchanged {ψ : Matrix a b ℂ} (h : Apart ψ) : Apart ψᵀ := fun i j k l => by simp only [transpose_apply]; rw [h k l i j, mul_comm]

/-- Turn the second carrier by `R` if the first one is at a marked place. -/
def ifThere (m : a → Prop) [DecidablePred m] (R : Matrix b b ℂ) (ψ : Matrix a b ℂ) : Matrix a b ℂ := of fun i k => if m i then (ψ * Rᵀ) i k else ψ i k

/-- **A turn with a condition does not keep it.** Take a place that is marked and one that is not, and a state of the second carrier that `R` moves out of its line. Then some pair of carriers with states of their own has none afterwards. So no chain of turns of each carrier alone, and exchanges, is a turn with a condition. -/
theorem condition_ties (m : a → Prop) [DecidablePred m] {i j : a} (hi : m i) (hj : ¬m j) (R : Matrix b b ℂ) {k l : b} (kl : k ≠ l) (moves : R l k ≠ 0) :
    ∃ ψ : Matrix a b ℂ, Apart ψ ∧ ¬Apart (ifThere m R ψ) := by
  refine ⟨of fun _ y => if y = k then 1 else 0, fun _ _ _ _ => by simp only [of_apply]; ring, fun h => ?_⟩
  have := h j i k l
  simp [ifThere, hi, hj, mul_apply, kl.symm] at this
  exact moves this

/-- The pulse of two exchanges as one act: `(1 + i R ⊗ S)/√2`. -/
def pulse (R : Matrix a a ℂ) (S : Matrix b b ℂ) (ψ : Matrix a b ℂ) : Matrix a b ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (ψ + Complex.I • (R * ψ * Sᵀ))

/-- **One pulse for the pair is not a pulse for each.** If the two exchanges move `i` to `j` and `k` to `l`, the one pulse ties two carriers that were apart. -/
theorem pulse_ties (R : Matrix a a ℂ) (S : Matrix b b ℂ) {i j : a} {k l : b} (kl : k ≠ l) (ij : i ≠ j) (hR : ∀ x, R x i = if x = j then 1 else 0) (hS : ∀ y, S y k = if y = l then 1 else 0) :
    Apart (single i k (1 : ℂ)) ∧ ¬Apart (pulse R S (single i k 1)) := by
  constructor
  · intro p q r s
    simp only [single_apply]; split_ifs <;> simp_all
  · intro h
    have e (x : a) (y : b) : (R * single i k (1 : ℂ) * Sᵀ) x y = (if x = j then 1 else 0) * if y = l then 1 else 0 := by
      rw [mul_apply, Finset.sum_eq_single k]
      · rw [mul_apply, Finset.sum_eq_single i]
        · simp [hR, hS]
        · intro z _ hz; simp [single_apply, hz.symm]
        · simp
      · intro z _ hz
        rw [mul_apply, Finset.sum_eq_zero, zero_mul]
        intro w _; simp [single_apply, hz.symm]
      · simp
    have := h i j k l
    simp [pulse, e, single_apply, ij, ij.symm, kl, kl.symm] at this

end E8Action.JointPulse
