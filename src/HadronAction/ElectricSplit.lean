import HadronAction.JointRoutine
import HadronSubstrate.Composite

/-!
# What electricity can give between the proton and the neutron

`JointRoutine.nucleon_ticks` leaves the electric label as the thing that tells uud from udd. Here the laws of the links are applied to it (`E8Action.LinkWorld`, `CoulombKernel`): a charge at rest has a field on the links, and a charge that hops writes one unit on its link. The price of both is a square, so it is never negative.

A quark has the charge `1/6 + 1/2` (u) or `1/6 − 1/2` (d) (`split`). The first part is the same for both.

| Part of the electric work | Proton against neutron | Theorem |
| --- | --- | --- |
| The current of a joint step | **The same.** The whole keeps its total, so the shared `1/6` drops out. What is left is the move of the odd quark | `proton_current`, `neutron_current` |
| The rates at rest | **The proton pays more**, for each cost that is a square, and on average by one ninth of the cost of three unit charges | `rest_difference`, `proton_pays_more` |

**So electricity does not pay the `σ/2` of the neutron. It has the wrong sign.**
* What pays it must cover this too: the neutron is heavier although the proton has more electric work.
* The price of a charge has the factor `α` (`E8Transitions.OneNumber.saving_is`). `σ/2` has none. The row agrees with this: the proton has a term in `α`, and the neutron has none.
* So the source is a price of d against u which is not an electric force.

The pairs in the proton cancel, and in the neutron they do not (`pairs`). So with one common distance the proton has only the work of each quark on itself.
-/

namespace HadronAction.ElectricSplit
open HadronSubstrate Finset

/-- The nucleon with its odd quark at `k`: `false` is the proton, d among two u. `true` is the neutron, u among two d. -/
def parts (n : Bool) (k i : Fin 3) : Quark := if (i = k) = (n = true) then .up else .down

theorem parts_proton (k i : Fin 3) : parts false k i = if i = k then .down else .up := by simp [parts]
theorem parts_neutron (k i : Fin 3) : parts true k i = if i = k then .up else .down := by simp [parts]

/-- **The shared part of the charge, and the part that turns.** -/
theorem split : Quark.up.charge = 1 / 6 + 1 / 2 ∧ Quark.down.charge = 1 / 6 - 1 / 2 := by
  rw [Quark.charge_up, Quark.charge_down]; norm_num

/-! ## The current -/

section current
variable {A : Type*} [AddCommGroup A] [Module ℚ A] (δ : Fin 3 → A) (kept : ∑ i, δ i = 0) (k : Fin 3)
include kept

/-- The current of a step of the proton: the move of its d, turned. -/
theorem proton_current : ∑ i, (parts false k i).charge • δ i = -δ k := by
  have e (i : Fin 3) : (parts false k i).charge • δ i = (2 / 3 : ℚ) • δ i - if i = k then δ i else 0 := by
    rw [parts_proton]
    split_ifs
    · rw [Quark.charge_down]; module
    · rw [Quark.charge_up]; module
  simp only [e, sum_sub_distrib, ← smul_sum, kept, smul_zero, sum_ite_eq', mem_univ, ite_true, zero_sub]

/-- The current of a step of the neutron: the move of its u. -/
theorem neutron_current : ∑ i, (parts true k i).charge • δ i = δ k := by
  have e (i : Fin 3) : (parts true k i).charge • δ i = (-1 / 3 : ℚ) • δ i + if i = k then δ i else 0 := by
    rw [parts_neutron]
    split_ifs
    · rw [Quark.charge_up]; module
    · rw [Quark.charge_down]; module
  simp only [e, sum_add_distrib, ← smul_sum, kept, smul_zero, sum_ite_eq', mem_univ, ite_true, zero_add]

end current

/-! ## At rest -/

/-- The electric cost of three charges: `K i j` is the potential of `j` at `i`. -/
def cost (K : Fin 3 → Fin 3 → ℚ) (q : Fin 3 → ℚ) : ℚ := ∑ i, ∑ j, q i * K i j * q j

/-- **The difference at rest**, over the three places of the odd quark: one third of the cost of three unit charges, so one ninth for each place. No symmetry of `K` between the places is asked. -/
theorem rest_difference (K : Fin 3 → Fin 3 → ℚ) :
    ∑ k, (cost K (fun i => (parts false k i).charge) - cost K fun i => (parts true k i).charge) = 1 / 3 * cost K fun _ => 1 := by
  simp only [cost, parts_proton, parts_neutron, Fin.sum_univ_three]
  simp [Quark.charge_up, Quark.charge_down]
  ring

/-- **The proton pays more**, whenever the cost is never negative. -/
theorem proton_pays_more (K : Fin 3 → Fin 3 → ℚ) (square : ∀ q, 0 ≤ cost K q) :
    ∑ k, cost K (fun i => (parts true k i).charge) ≤ ∑ k, cost K fun i => (parts false k i).charge := by
  have h := rest_difference K
  rw [sum_sub_distrib] at h
  linarith [square fun _ => 1]

/-- The products of the charges over the three pairs: none is left in the proton, and `−1/3` in the neutron. -/
theorem pairs (k : Fin 3) :
    let s (n : Bool) := (parts n k 0).charge * (parts n k 1).charge + (parts n k 0).charge * (parts n k 2).charge + (parts n k 1).charge * (parts n k 2).charge
    s false = 0 ∧ s true = -1 / 3 := by
  fin_cases k <;> simp [parts, Quark.charge_up, Quark.charge_down] <;> norm_num

end HadronAction.ElectricSplit
