import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic

/-!
# When is a state a held record?

`Execution.AdmittedExecution` takes the reading and the pair of the Protocol from outside, so it fits each update, also one on an empty state. This module gives a test that reads the state and the update alone.

`Held M z ψ s`: **something is there, it turns at one rate, and it needs both of its parts.** `M` is the update with the factor `z` for each tick, or its generator with the rate `z`. `s` is one part of the pair and the rest is the other.

| Clause | It keeps out |
| --- | --- |
| `ψ ≠ 0` | An empty state (`empty_not`) |
| `M ψ = z ψ` | A state that changes its form |
| `M (cut s ψ) ≠ z (cut s ψ)` | A pair that is only a way of writing. `apart_not`: if the update does not join the two parts, the test fails |

* `still_not`: the update that does nothing holds no record.
* `joined_iff`: the last clause says that the update takes something from one part to the other, or changes the part itself. `both_there`: so both parts have weight.
* **It asks for a coupling and not for unequal drives.** `UnitaryPillars.UnitaryProtocol` asks for both. A pair with equal drives can pass here and has no model there.

**Held at one place, or moving?** `never_moves`: a state with one rate has the same weight at each index for all time. `shifted`: if the update is the same at each place, each shift of a held state is held at the same rate. **So a held state that is at one place does not move at all, and nothing in the update chooses its place.** What moves is a wave on many places. So for a record that can move, "held" can only be about its parts, and not about where it is.

**Parts side by side** (`Held.left`, `Held.right`): the rates add, and a pair inside one part holds as before. So parts that only stand side by side make no pair between them.

No substrate is assumed here.
-/

namespace PersistenceMechanics.HeldRecord
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The part of the state on `s`. -/
def cut (s : ι → Bool) (ψ : ι → ℂ) : ι → ℂ := fun i => if s i then ψ i else 0

/-- **A held record.** -/
structure Held (M : Matrix ι ι ℂ) (z : ℂ) (ψ : ι → ℂ) (s : ι → Bool) : Prop where
  there : ψ ≠ 0
  turns : M *ᵥ ψ = z • ψ
  joined : M *ᵥ cut s ψ ≠ z • cut s ψ

omit [DecidableEq ι] in
theorem empty_not (M : Matrix ι ι ℂ) (z : ℂ) (s : ι → Bool) : ¬Held M z 0 s := fun h => h.there rfl

/-- **The update that does nothing holds no record.** -/
theorem still_not (z : ℂ) (ψ : ι → ℂ) (s : ι → Bool) : ¬Held (1 : Matrix ι ι ℂ) z ψ s := fun h => by
  have e := h.turns
  rw [one_mulVec] at e
  refine h.joined ?_
  rw [one_mulVec]
  funext i
  have := congrFun e i
  simp only [Pi.smul_apply, smul_eq_mul, cut] at this ⊢
  split_ifs
  · exact this
  · rw [mul_zero]

omit [DecidableEq ι] in
/-- **Two parts that the update does not join are no pair.** -/
theorem apart_not {M : Matrix ι ι ℂ} {s : ι → Bool} (apart : ∀ i j, s i ≠ s j → M i j = 0) (z : ℂ) (ψ : ι → ℂ) : ¬Held M z ψ s := fun h => h.joined <| by
  funext i
  have e := congrFun h.turns i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, cut] at e ⊢
  by_cases k : s i
  · rw [ite_eq_left k, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases l : s j
    · rw [ite_eq_left l]
    · rw [ite_eq_right l, apart i j (by simp [k, l])]; simp
  · rw [ite_eq_right k, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases l : s j
    · rw [apart i j (by simp [k, l]), zero_mul]
    · rw [ite_eq_right l, mul_zero]

omit [DecidableEq ι] in
/-- **Both parts have weight.** -/
theorem both_there {M : Matrix ι ι ℂ} {z : ℂ} {ψ : ι → ℂ} {s : ι → Bool} (h : Held M z ψ s) : cut s ψ ≠ 0 ∧ cut s ψ ≠ ψ :=
  ⟨fun e => h.joined (by rw [e]; simp), fun e => h.joined (by rw [e]; exact h.turns)⟩

omit [DecidableEq ι] in
/-- The last clause, at one index. -/
theorem joined_iff (M : Matrix ι ι ℂ) (z : ℂ) (ψ : ι → ℂ) (s : ι → Bool) : M *ᵥ cut s ψ ≠ z • cut s ψ ↔ ∃ i, (M *ᵥ cut s ψ) i ≠ z * cut s ψ i := by
  rw [Function.ne_iff]; rfl

/-- **A held state does not move.** Its weight at each index is the same after each number of ticks. -/
theorem never_moves {M : Matrix ι ι ℂ} {z : ℂ} {ψ : ι → ℂ} {s : ι → Bool} (h : Held M z ψ s) (unit : ‖z‖ = 1) (t : ℕ) (i : ι) : ‖((M ^ t) *ᵥ ψ) i‖ = ‖ψ i‖ := by
  have : (M ^ t) *ᵥ ψ = z ^ t • ψ := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← mulVec_mulVec, h.turns, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  rw [this, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, unit, one_pow, one_mul]

omit [DecidableEq ι] in
/-- **Nothing chooses its place.** `e` is a shift that the update does not see. -/
theorem shifted {M : Matrix ι ι ℂ} {z : ℂ} {ψ : ι → ℂ} {s : ι → Bool} (e : ι ≃ ι) (same : ∀ i j, M (e i) (e j) = M i j) (h : Held M z ψ s) : Held M z (ψ ∘ e) (s ∘ e) := by
  have go (φ : ι → ℂ) : M *ᵥ (φ ∘ e) = (M *ᵥ φ) ∘ e := by
    funext i
    simp only [mulVec, dotProduct, Function.comp]
    rw [← Equiv.sum_comp e fun j => M (e i) j * φ j]
    simp only [same]
  have c : cut (s ∘ e) (ψ ∘ e) = cut s ψ ∘ e := rfl
  refine ⟨fun k => h.there ?_, ?_, fun k => h.joined ?_⟩
  · funext i; simpa using congrFun k (e.symm i)
  · rw [go, h.turns]; rfl
  · rw [c, go] at k
    funext i; simpa using congrFun k (e.symm i)

/-! ## Parts side by side -/

section beside
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Two updates side by side, as generators: each acts on its own part. -/
def both (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ := kroneckerMap (· * ·) A 1 + kroneckerMap (· * ·) 1 B

/-- The state of two parts, each with its own. -/
def pair (ψ : ι → ℂ) (φ : κ → ℂ) : ι × κ → ℂ := fun x => ψ x.1 * φ x.2

theorem both_pair (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (ψ : ι → ℂ) (φ : κ → ℂ) : both A B *ᵥ pair ψ φ = pair (A *ᵥ ψ) φ + pair ψ (B *ᵥ φ) := by
  have one : kroneckerMap (· * ·) A (1 : Matrix κ κ ℂ) *ᵥ pair ψ φ = pair (A *ᵥ ψ) φ := by
    funext ⟨i, k⟩
    simp only [mulVec, dotProduct, pair, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single k (fun l _ h => by simp [Matrix.one_apply_ne h.symm]) (by simp), Matrix.one_apply_eq]; ring
  have two : kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) B *ᵥ pair ψ φ = pair ψ (B *ᵥ φ) := by
    funext ⟨i, k⟩
    simp only [mulVec, dotProduct, pair, kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun l _ h => by simp [Matrix.one_apply_ne h.symm]) (by simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Matrix.one_apply_eq]; ring
  rw [both, add_mulVec, one, two]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pair_zero {ψ : ι → ℂ} {φ : κ → ℂ} : pair ψ φ = 0 ↔ ψ = 0 ∨ φ = 0 := by
  constructor
  · intro h
    by_contra n
    obtain ⟨a, b⟩ := not_or.1 n
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a
    obtain ⟨k, hk⟩ := Function.ne_iff.1 b
    exact mul_ne_zero hi hk (congrFun h (i, k))
  · rintro (h | h) <;> funext x <;> simp [pair, h]

/-- **A held record next to a part that turns at one rate is held**, by the same pair. The rates add. -/
theorem Held.left {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {y z : ℂ} {ψ : ι → ℂ} {φ : κ → ℂ} {s : ι → Bool} (h : Held A y ψ s) (there : φ ≠ 0) (turns : B *ᵥ φ = z • φ) :
    Held (both A B) (y + z) (pair ψ φ) (fun x => s x.1) where
  there := fun e => (pair_zero.1 e).elim h.there there
  turns := by rw [both_pair, h.turns, turns]; funext x; simp [pair]; ring
  joined := fun e => by
    have c : cut (fun x : ι × κ => s x.1) (pair ψ φ) = pair (cut s ψ) φ := by funext x; simp only [cut, pair]; split_ifs <;> simp
    rw [c, both_pair, turns] at e
    refine (pair_zero.1 (?_ : pair (A *ᵥ cut s ψ - y • cut s ψ) φ = 0)).elim (fun k => h.joined (sub_eq_zero.1 k)) there
    funext x
    have := congrFun e x
    simp only [pair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination this

/-- The same for the second part. -/
theorem Held.right {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {y z : ℂ} {ψ : ι → ℂ} {φ : κ → ℂ} {s : κ → Bool} (h : Held B z φ s) (there : ψ ≠ 0) (turns : A *ᵥ ψ = y • ψ) :
    Held (both A B) (y + z) (pair ψ φ) (fun x => s x.2) where
  there := fun e => (pair_zero.1 e).elim there h.there
  turns := by rw [both_pair, h.turns, turns]; funext x; simp [pair]; ring
  joined := fun e => by
    have c : cut (fun x : ι × κ => s x.2) (pair ψ φ) = pair ψ (cut s φ) := by funext x; simp only [cut, pair]; split_ifs <;> simp
    rw [c, both_pair, turns] at e
    refine (pair_zero.1 (?_ : pair ψ (B *ᵥ cut s φ - z • cut s φ) = 0)).elim there fun k => h.joined (sub_eq_zero.1 k)
    funext x
    have := congrFun e x
    simp only [pair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination this
end beside

end PersistenceMechanics.HeldRecord
