import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# How much room a decay needs

An update that loses nothing turns the state `v`. The state is still `v` with amplitude `aⁿ` after `n` ticks: the decay law.
What has left `v` must be somewhere, in states that can be told apart from `v` and from each other.

* `new_part`: what leaves in a tick is at right angles to `v` now and at every earlier tick. So it needs a slot that was
  not in use before.
* `one_slot_each_tick`: a decay that keeps its law for `T` ticks needs at least `T` slots besides `v`. The rate does not
  matter: a slow decay needs as many as a fast one. `E8Action.Execution.HandoffUpdate` uses exactly this many.
* `finite_no_law`: so a finite whole keeps no decay law forever.

A slot is a state and not a site. A product that moves away on an open lattice is in a new state each tick, on sites that
already exist (`E8Action.RecordSupply.translation_open`). So a decay needs empty room. It does not need new sites.
-/

namespace PersistenceMechanics.DecayRoom
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) (v : E) (a : ℂ)

/-- What leaves `v` in one tick. -/
def left : E := U v - a • v

theorem pow_inner (n : ℕ) (x y : E) : ⟪(U ^ n) x, (U ^ n) y⟫_ℂ = ⟪x, y⟫_ℂ := (U ^ n).inner_map_map x y

/-- **What leaves is new.** It is at right angles to the state at this tick and at every earlier one. -/
theorem new_part {T : ℕ} (law : ∀ n ≤ T, ⟪v, (U ^ n) v⟫_ℂ = a ^ n) {j k : ℕ} (hjk : j ≤ k) (hk : k < T) :
    ⟪(U ^ j) v, (U ^ k) (left U v a)⟫_ℂ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have e : (U ^ (j + m)) (left U v a) = (U ^ j) ((U ^ (m + 1)) v - a • (U ^ m) v) := by
    simp only [left, map_sub, map_smul, pow_add, pow_one, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [e, pow_inner, inner_sub_right, inner_smul_right, law _ (by omega), law _ (by omega), pow_succ]
  ring

/-- **One slot for each tick.** -/
theorem one_slot_each_tick [FiniteDimensional ℂ E] {T : ℕ} (hv : ‖v‖ = 1) (ha : ‖a‖ ≠ 1)
    (law : ∀ n ≤ T, ⟪v, (U ^ n) v⟫_ℂ = a ^ n) : T + 1 ≤ Module.finrank ℂ E := by
  have hw : left U v a ≠ 0 := fun h => ha <| by
    have := congrArg norm (sub_eq_zero.1 h)
    rwa [U.norm_map, norm_smul, hv, mul_one, eq_comm] at this
  let f : Fin (T + 1) → E := Fin.cons v fun k : Fin T => (U ^ (k : ℕ)) (left U v a)
  have h0 (k : Fin T) : ⟪v, (U ^ (k : ℕ)) (left U v a)⟫_ℂ = 0 := by
    simpa using new_part U v a law (Nat.zero_le k) k.2
  have h1 (j k : Fin T) (h : j < k) : ⟪(U ^ (j : ℕ)) (left U v a), (U ^ (k : ℕ)) (left U v a)⟫_ℂ = 0 := by
    have e : (U ^ (j : ℕ)) (left U v a) = (U ^ ((j : ℕ) + 1)) v - a • (U ^ (j : ℕ)) v := by
      simp only [left, map_sub, map_smul, pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [e, inner_sub_left, inner_smul_left, new_part U v a law (by omega) k.2, new_part U v a law (by omega) k.2]
    simp
  have ne (i) : f i ≠ 0 := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [f] using norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
    · simpa [f] using hw
  have orth : Pairwise fun i j => ⟪f i, f j⟫_ℂ = 0 := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · intro _; simpa [f] using h0 j
    · intro _; simpa [f] using inner_eq_zero_symm.1 (h0 i)
    · intro hij
      rcases lt_trichotomy i j with h | h | h
      · simpa [f] using h1 i j h
      · exact absurd (congrArg _ h) hij
      · simpa [f] using inner_eq_zero_symm.1 (h1 j i h)
  simpa using (linearIndependent_of_ne_zero_of_inner_eq_zero ne orth).fintype_card_le_finrank

/-- **A finite whole keeps no decay law forever.** -/
theorem finite_no_law [FiniteDimensional ℂ E] (hv : ‖v‖ = 1) (ha : ‖a‖ ≠ 1) :
    ¬ ∀ n, ⟪v, (U ^ n) v⟫_ℂ = a ^ n := fun h => by
  have := one_slot_each_tick U v a (T := Module.finrank ℂ E) hv ha fun n _ => h n
  omega

end PersistenceMechanics.DecayRoom
