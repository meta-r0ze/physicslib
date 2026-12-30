import HadronSubstrate.AxialCount
import E8Action.ColourSinglet
import E8Action.Machine.SiteSeparation
import Mathlib.Data.Sym.Card

/-!
# In a colourless whole of three, colour names the parts

A register does not know which part is which. It has slots and what is in them. So how is a nucleon in the registers, if its colour state changes sign when two parts exchange their colours?

**No two parts of a colour singlet have one colour** (`distinct`). So the colour is a name for the part. Write what is at colour `0`, at colour `1` and at colour `2`, and nothing else.

* `same_in_each_order`: **each order of the parts gives the same amplitude, up to the sign of the order.** So the part numbers can go and nothing is lost. `lossless`: the six orders share the weight alike.
* `forgets_all`: the sum over the orders with no sign is zero (`HadronTransfer.OverlapSlots.erases` has it for the nucleon). So the sign of the order has to be read along.
* `colour_moves`: two simple roots of E8 exchange the colours. They keep u and d apart, and leave the axis of the reference alone.
* **What is left is symmetric because the record does not show colour.** To exchange what is at two colours is to relabel the colours. If this does not change the record, the amplitude is symmetric in spin and u or d together. This is what `AxialCount` takes, so its `5/3` does not need the sign of an exchange of two carriers. `states_blind`: there are 20 such states of four contents, those of the nucleon and of Δ.

**The rival.** A record that does not show colour could also turn its sign at each exchange of two colours. `states_odd`: then there are 4 states and no Δ, and `odd_axial`: the axial count is `−1` and not `5/3`. If each carrier turns by itself, as in `E8Action.RootMeet`, this state is not colourless, since its parts do not make the singlet. If a root event moves the whole bank, it is held as well as the other. So for that rule "a relabeling of the colours gives the record back with no sign" is a premise.

**Premises.** The three parts are at one place, or in one common orbit. The colours are the three axes beside the reference.
-/

namespace HadronSubstrate.ColourNames
open E8Action.ColourSinglet

/-- **No two parts of the singlet have one colour.** -/
theorem distinct : ∀ a b c : Fin 3, eps3 a b c ≠ 0 → a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  intro a b c h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> fin_cases a <;> simp [eps3] <;>
    first | (fin_cases c <;> simp) | (fin_cases b <;> simp)

theorem eps_order : ∀ c : Equiv.Perm (Fin 3), eps3 (c 0) (c 1) (c 2) = ((Equiv.Perm.sign c : ℤ) : ℂ) := by
  intro c
  have t : ∀ c : Equiv.Perm (Fin 3),
      (c = 1 ∨ c = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ c = Equiv.swap 1 2 * Equiv.swap 0 1) ∧ Equiv.Perm.sign c = 1 ∨
      (c = Equiv.swap 0 1 ∨ c = Equiv.swap 1 2 ∨ c = Equiv.swap 0 2) ∧ Equiv.Perm.sign c = -1 := by decide +kernel
  rcases t c with ⟨h, s⟩ | ⟨h, s⟩ <;> rw [s] <;> rcases h with rfl | rfl | rfl <;>
    simp [eps3, Equiv.swap_apply_def]

section
variable {K : Type*}

/-- Part `i` has the colour `c i` and the content `k i`. Colours make the singlet. -/
noncomputable def whole (s : (Fin 3 → K) → ℂ) (c : Equiv.Perm (Fin 3)) (k : Fin 3 → K) : ℂ := eps3 (c 0) (c 1) (c 2) * s k

/-- It does not matter for `s` in which order the parts are. -/
def Even (s : (Fin 3 → K) → ℂ) : Prop := ∀ (π : Equiv.Perm (Fin 3)) k, s (k ∘ π) = s k

/-- **Each order of the parts gives the amplitude of what is at each colour**, up to the sign of the order. `f` is the content at each colour. -/
theorem same_in_each_order {s : (Fin 3 → K) → ℂ} (h : Even s) (c : Equiv.Perm (Fin 3)) (f : Fin 3 → K) :
    whole s c (f ∘ c) = ((Equiv.Perm.sign c : ℤ) : ℂ) * s f := by rw [whole, h, eps_order]

/-- **Nothing is lost**: the weight of all orders is six times that of the contents. -/
theorem lossless [Fintype K] [DecidableEq K] (s : (Fin 3 → K) → ℂ) :
    ∑ c : Equiv.Perm (Fin 3), ∑ k, ‖whole s c k‖ ^ 2 = 6 * ∑ k, ‖s k‖ ^ 2 := by
  have one (c : Equiv.Perm (Fin 3)) (k) : ‖whole s c k‖ ^ 2 = ‖s k‖ ^ 2 := by
    rw [whole, eps_order, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign c) with e | e <;> simp [e]
  simp only [one, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- **With no sign all is lost.** -/
theorem forgets_all {s : (Fin 3 → K) → ℂ} (h : Even s) (f : Fin 3 → K) :
    ∑ c : Equiv.Perm (Fin 3), whole s c (f ∘ c) = 0 := by
  simp only [same_in_each_order h, ← Finset.sum_mul]
  have z : ∑ c : Equiv.Perm (Fin 3), (Equiv.Perm.sign c : ℤ) = 0 := by decide +kernel
  rw [← Int.cast_sum, z]; simp
end

open E8Action E8Action.SiteSeparation CarrierWeyl CarrierParity in
/-- **Two simple roots of E8 exchange the colours** `1, 2` and `2, 3`. They keep the axis `0` of the reference, and what is `+` stays `+`. -/
theorem colour_moves :
    (simple 0 1 (axisLabel 1) = axisLabel 2 ∧ simple 0 1 (axisLabel 2) = axisLabel 1 ∧ simple 0 1 (axisLabel 3) = axisLabel 3 ∧ simple 0 1 (axisLabel 0) = axisLabel 0) ∧
    (simple 0 2 (axisLabel 2) = axisLabel 3 ∧ simple 0 2 (axisLabel 3) = axisLabel 2 ∧ simple 0 2 (axisLabel 1) = axisLabel 1 ∧ simple 0 2 (axisLabel 0) = axisLabel 0) ∧
    ∀ j x, simple 0 j (antipode 0 x) = antipode 0 (simple 0 j x) := by decide +kernel

/-- **Contents that do not show colour**: 20 for the four contents u or d, up or down. -/
theorem states_blind : Fintype.card (Sym (Fin 4) 3) = 20 := by
  rw [Sym.card_sym_eq_choose]; decide

/-- The rival has 4. -/
theorem states_odd : ((Finset.univ : Finset (Fin 4)).powersetCard 3).card = 4 := by decide

open AxialCount

/-- The rival proton: u up, u down and d up, with a sign for each exchange. -/
def oddProton : Vec := ([([0,1,2], 1), ([0,2,1], -1), ([1,0,2], -1), ([1,2,0], 1), ([2,0,1], 1), ([2,1,0], -1)] : List (List ℕ × ℚ)).foldl
  (fun acc p => vadd acc (perm p.1 (ket3 0 2 1)) p.2) zero

/-- **The axial count of the rival is `−1`.** -/
theorem odd_axial : inner oddProton (total tauPlus (total tauMinus oddProton)) = inner oddProton oddProton ∧ inner oddProton oddProton = 6 ∧
    inner oddProton (total sigmaTauPlus (total tauMinus oddProton)) = -6 := by decide +kernel

end HadronSubstrate.ColourNames
