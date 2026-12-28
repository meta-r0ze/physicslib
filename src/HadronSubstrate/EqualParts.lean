import HadronSubstrate.AxialCount
import Mathlib.Basic.Real.Basic

/-!
# The parts of a nucleon read alike

A share of a whole for each part needs a reason why no part gets more. For three quarks the reason is the state itself. The colours of a singlet turn their sign if two quarks change places, and the whole state of like carriers does so too. So the rest of the state, spin and label, does not change (`AxialCount`).

* `same_reading`: **if a change of places turns only the sign of the state, or nothing, each reading of one part has the same value for all parts.** It holds for any number of parts, any states of a part and any reading.
* `proton_same`, `neutron_same`: the two states of `AxialCount` do not change.
* `share`: **so each quark has one third of any reading that is a sum over the quarks**, and also where one of them is a d and two are u.

This is for like carriers in one common state of motion. It says nothing of Λ: the s has another line, and its state is not in `AxialCount`.
-/

namespace HadronSubstrate.EqualParts
open Finset

section general
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- The reading `O` of the part `i` in the state `ψ`. -/
def reading (ψ : (ι → A) → ℝ) (O : A → A → ℝ) (i : ι) : ℝ := ∑ x : ι → A, ∑ a, ψ x * O (x i) a * ψ (Function.update x i a)

omit [DecidableEq A] in
/-- **All parts read alike.** `sign` is `1` or `−1` for each change of places. -/
theorem same_reading {ψ : (ι → A) → ℝ} (O : A → A → ℝ) (σ : Equiv.Perm ι) {sign : ℝ} (unit : sign * sign = 1) (same : ∀ x, ψ (x ∘ σ) = sign * ψ x) (i : ι) : reading ψ O (σ i) = reading ψ O i := by
  symm
  unfold reading
  rw [← (σ.arrowCongr (Equiv.refl A)).symm.sum_comp]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  have e : (σ.arrowCongr (Equiv.refl A)).symm x = x ∘ σ := rfl
  have u : Function.update (x ∘ σ) i a = Function.update x (σ i) a ∘ σ := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (σ.injective.ne h)]
  rw [e, u, same, same, Function.comp]
  linear_combination (ψ x * O (x (σ i)) a * ψ (Function.update x (σ i) a)) * unit

omit [DecidableEq A] in
/-- **Then each part has the same share.** -/
theorem share {n : ℕ} (hn : 0 < n) {ψ : (Fin n → A) → ℝ} (O : A → A → ℝ) (same : ∀ (σ : Equiv.Perm (Fin n)) x, ψ (x ∘ σ) = ψ x) {M : ℝ} (total : ∑ i, reading ψ O i = M) (i : Fin n) : reading ψ O i = M / n := by
  have all : ∀ j, reading ψ O j = reading ψ O i := fun j => by
    simpa using same_reading O (Equiv.swap i j) (sign := 1) (one_mul 1) (fun x => by rw [same, one_mul]) i
  rw [sum_congr rfl fun j _ => all j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  rw [eq_div_iff (by exact_mod_cast hn.ne'), mul_comm]; exact total
end general

/-- A state of `AxialCount` as a function of the states of the three quarks. -/
def amplitude (v : AxialCount.Vec) (x : Fin 3 → Fin 4) : ℚ := AxialCount.get v ((x 0).val + 4 * (x 1).val + 16 * (x 2).val)

theorem proton_same : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 4), amplitude AxialCount.proton (x ∘ σ) = amplitude AxialCount.proton x := by decide +kernel
theorem neutron_same : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 4), amplitude AxialCount.neutron (x ∘ σ) = amplitude AxialCount.neutron x := by decide +kernel

/-- **Each quark of a proton or a neutron has one third of each reading.** -/
theorem nucleon_share {v : AxialCount.Vec} (hv : v = AxialCount.proton ∨ v = AxialCount.neutron) (O : Fin 4 → Fin 4 → ℝ) {M : ℝ} (total : ∑ i, reading (fun x => (amplitude v x : ℝ)) O i = M) (i : Fin 3) :
    reading (fun x => (amplitude v x : ℝ)) O i = M / 3 := by
  have := share (by norm_num) O (fun σ x => by rcases hv with rfl | rfl <;> norm_cast; exacts [proton_same σ x, neutron_same σ x]) total i
  exact_mod_cast this

end HadronSubstrate.EqualParts
