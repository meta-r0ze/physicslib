import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Two carriers that each hop by themselves

`Ψ a b` is the amplitude for one carrier at `a` and one at `b`. If each hops by itself with the table `T`, the change is `T Ψ + Ψ Tᵀ` (`own`). It has no term that reads both.

* `minus`: **let no slot ever hold two carriers. Then the exchange has the minus sign.** It asks for a way of links between each two slots, and for a price at each place, as a field gives. It asks for no whole turn, no frame and no bank.
* `reading_allows`: let a hop look first, and not go to a full slot. Then each amplitude with the plus sign stays allowed. **So a rule that blocks is a term that reads both carriers.**

**Why a price at each place?** With equal places alone some pairs with the plus sign never meet, because of their shape. A price at one place breaks this.

**Premise.** Each carrier hops by itself. For the rate of a held record this says that it is the same beside another record (`PersistenceMechanics.JointParts.bill_adds`, `SpokeRead.rule_test`).
-/

namespace E8Action.OwnHops
open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The change of `Ψ` if each carrier hops by itself. -/
def own (T Ψ : Matrix X X ℂ) : Matrix X X ℂ := T * Ψ + Ψ * Tᵀ

/-- A price at the place `i`. -/
def price (i : X) : Matrix X X ℂ := diagonal (Pi.single i 1)

/-- The hop between `i` and `j` alone, there and back. -/
def link (T : Matrix X X ℂ) (i j : X) : Matrix X X ℂ := price i * T * price j + price j * T * price i

omit [DecidableEq X] in
theorem own_comm (A B Ψ : Matrix X X ℂ) : own (A * B - B * A) Ψ = own A (own B Ψ) - own B (own A Ψ) := by
  simp only [own, transpose_sub, transpose_mul]
  noncomm_ring

theorem link_is (T : Matrix X X ℂ) {i j : X} (ij : i ≠ j) :
    link T i j = -(price i * (price j * T - T * price j) - (price j * T - T * price j) * price i) := by
  have z : price i * price j = 0 := by
    rw [price, price, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; funext k
    by_cases h : k = i
    · subst h; simp [ij]
    · simp [h]
  have z' : price j * price i = 0 := by
    rw [price, price, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; funext k
    by_cases h : k = i
    · subst h; simp [ij]
    · simp [h]
  have e1 : price i * (price j * T) = 0 := by rw [← mul_assoc, z, zero_mul]
  have e2 : T * price j * price i = 0 := by rw [mul_assoc, z', mul_zero]
  rw [mul_sub, sub_mul, e1, e2, link]
  noncomm_ring

theorem link_apply (T : Matrix X X ℂ) (i j a k : X) :
    link T i j a k = (if a = i ∧ k = j then T i j else 0) + if a = j ∧ k = i then T j i else 0 := by
  simp only [link, price, Matrix.add_apply, mul_diagonal, diagonal_mul, Pi.single_apply]
  by_cases a1 : a = i <;> by_cases k1 : k = j <;> by_cases a2 : a = j <;> by_cases k2 : k = i <;>
    simp [a1, k1, a2, k2] <;> simp_all

/-- One hop goes from `y` to `x`. -/
def Linked (T : Matrix X X ℂ) (x y : X) : Prop := x ≠ y ∧ T x y ≠ 0

/-- **Own hops and one carrier for each slot give the minus sign.** `P` has the amplitudes that are allowed. -/
theorem minus (T : Matrix X X ℂ) (P : Submodule ℂ (Matrix X X ℂ))
    (one : ∀ Ψ ∈ P, ∀ a, Ψ a a = 0)
    (hop : ∀ Ψ ∈ P, own T Ψ ∈ P) (priced : ∀ i, ∀ Ψ ∈ P, own (price i) Ψ ∈ P)
    (way : ∀ a b, Relation.ReflTransGen (Linked T) a b) {Ψ : Matrix X X ℂ} (h : Ψ ∈ P) : Ψᵀ = -Ψ := by
  have inner (j) : ∀ Ψ ∈ P, own (price j * T - T * price j) Ψ ∈ P := fun Ψ h => by
    rw [own_comm]; exact P.sub_mem (priced j _ (hop _ h)) (hop _ (priced j _ h))
  have edge {i j : X} (ij : i ≠ j) : ∀ Ψ ∈ P, own (link T i j) Ψ ∈ P := fun Ψ h => by
    have e : own (link T i j) Ψ = -own (price i * (price j * T - T * price j) - (price j * T - T * price j) * price i) Ψ := by
      rw [link_is T ij, own, own, transpose_neg, neg_mul, mul_neg]; abel
    rw [e, own_comm]
    exact P.neg_mem (P.sub_mem (priced i _ (inner j _ h)) (inner j _ (priced i _ h)))
  have all (a b : X) : ∀ Ψ ∈ P, Ψ a b + Ψ b a = 0 := by
    induction way a b with
    | refl => intro Ψ h; rw [one Ψ h]; ring
    | @tail c b _ cb ih =>
      intro Ψ h
      obtain ⟨ne, t⟩ := cb
      by_cases ab : a = b
      · subst ab; rw [one Ψ h]; ring
      have m := edge ne Ψ h
      by_cases ac : a = c
      · subst ac
        have d := one _ m a
        simp only [own, Matrix.add_apply, Matrix.mul_apply, transpose_apply, link_apply] at d
        simp [ne, Finset.sum_ite_eq'] at d
        have : T a b * (Ψ a b + Ψ b a) = 0 := by linear_combination d
        exact (mul_eq_zero.1 this).resolve_left t
      · have d := ih _ m
        simp only [own, Matrix.add_apply, Matrix.mul_apply, transpose_apply, link_apply] at d
        simp [ne, ab, ac, Finset.sum_ite_eq'] at d
        have : T c b * (Ψ a b + Ψ b a) = 0 := by linear_combination d
        exact (mul_eq_zero.1 this).resolve_left t
  ext a b
  rw [transpose_apply, Matrix.neg_apply]
  linear_combination all a b Ψ h

/-- A hop that looks: what would go to a full slot is cut off. -/
def looks (T Ψ : Matrix X X ℂ) : Matrix X X ℂ := of fun a b => if a = b then 0 else own T Ψ a b

/-- **If a hop looks first, the plus sign stays**, with one carrier for each slot at all times, for each table `T`. -/
theorem reading_allows (T : Matrix X X ℂ) {Ψ : Matrix X X ℂ} (plus : Ψᵀ = Ψ) :
    (looks T Ψ)ᵀ = looks T Ψ ∧ ∀ a, looks T Ψ a a = 0 := by
  refine ⟨?_, fun a => by simp [looks]⟩
  have s : (own T Ψ)ᵀ = own T Ψ := by
    rw [own, transpose_add, transpose_mul, transpose_mul, transpose_transpose, plus]; abel
  ext a b
  simp only [transpose_apply, looks, of_apply, eq_comm (a := b)]
  by_cases h : a = b
  · simp [h]
  · simp only [h, ite_false]; exact congrFun (congrFun s a) b

end E8Action.OwnHops
