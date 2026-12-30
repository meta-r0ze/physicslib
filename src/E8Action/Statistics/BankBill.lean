import E8Action.Statistics.RootMeet
import PersistenceMechanics.JointParts

/-!
# What two carriers in one bank pay

`R` is the reflection in a root. One event for the bank has the generator `1 − R⊗R`, and one for each carrier has `(1−R)⊗1 + 1⊗(1−R)`. They differ by `(1−R)⊗(1−R)`.

* `rates`: if the two carriers have the rates `a` and `b`, the whole has `a + b` with an event for each, and `a + b − ab` with one for the bank. Two carriers that are both odd under `R` pay `4` or `0`.
* `agree`: **for the odd states of the carriers (`CarrierParity`) with no slot taken twice, the two are the same exactly if the separate turns fill no slot twice.** So where separate turns are allowed there is nothing to save.
* `infinitesimal`: **for the minus sign it is enough that the two parts that would meet in one slot cancel at first order**, for the twelve frames of `RootMeet`. No whole turn is asked for.

**Premise.** That each carrier has its own part toward a slot that the other one also goes to, before a slot can be taken only once. One event for the bank never tries either part, and then no sign follows (`WholeBank`). The states are odd under the opposite slot in one of the two places.
-/
noncomputable section
namespace E8Action.BankBill
open Matrix CarrierEvents CarrierWeyl CarrierParity RootMeet PersistenceMechanics.JointParts

/-- Two local rates do not determine the joint generator.
Units are the coefficient of 1-R. -/
theorem rates {X : Type} [Fintype X] [DecidableEq X] (R M : Matrix X X ℂ)
    (a b : ℂ) (h : Held (1-R) M a) (k : Held (1-R) Mᵀ b) :
    (1-R)*M + M*(1-R)ᵀ = (a+b) • M ∧
    M - R*M*Rᵀ = (a+b-a*b) • M := by
  refine ⟨bill_adds h k, ?_⟩
  unfold Held at h k
  rw [sub_mul, one_mul] at h k
  have t : M*Rᵀ = M - b • M := by
    have u := congrArg Matrix.transpose k
    rw [transpose_sub, transpose_mul, transpose_transpose, transpose_smul, transpose_transpose] at u
    rw [← u]; abel
  rw [show R*M = M - a • M by rw [← h]; abel, sub_mul,
    smul_mul_assoc, t, smul_sub, smul_smul, sub_smul, add_smul]
  abel

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 4000000 in
theorem orbit : ∀ c j (x y : Carrier c), (simple c j x ≠ x ∧ simple c j y ≠ y) →
    y = x ∨ y = simple c j x ∨ y = antipode c x ∨ y = antipode c (simple c j x) := by
  intro c j; fin_cases c <;> fin_cases j <;> decide +kernel

/-- For the embedded carrier readouts the generators agree precisely
when the separate generator does not fill a double slot. -/
theorem agree (c j) (M : Carrier c → Carrier c → ℂ)
    (odd : ∀ x y, M x (antipode c y) = - M x y) (empty : ∀ x, M x x = 0) :
    let r := simple c j
    (∀ x y, M x y - M (r x) (r y) =
      (M x y - M (r x) y) + (M x y - M x (r y))) ↔
    ∀ x, M (r x) x + M x (r x) = 0 := by
  intro r
  constructor
  · intro h x
    have t := h x x
    rw [empty, empty] at t
    linear_combination t
  intro h x y
  by_cases u : r x = x
  · rw [u]; ring
  by_cases v : r y = y
  · rw [v]; ring
  have s : r (r x) = x := Subtype.ext (simple_twice j x.val)
  have t := h x
  have comm (z) : r (antipode c z) = antipode c (r z) := commute c j z
  rcases show y = x ∨ y = r x ∨ y = antipode c x ∨ y = antipode c (r x)
    from orbit c j x y ⟨u,v⟩ with e | e | e | e <;> subst y <;>
    simp only [comm, s, odd, empty] <;> first | linear_combination t | linear_combination -t

/-- Just the forbidden diagonal of the independent infinitesimal
response suffices on the embedded sector. No finite pulse assumed. -/
theorem infinitesimal (c) (M : Carrier c → Carrier c → ℂ)
    (odd : ∀ x y, M x (antipode c y) = - M x y) (empty : ∀ x, M x x = 0)
    (safe : ∀ t ∈ frames, ∀ x, M (turn c t x) x + M x (turn c t x) = 0) :
    CarrierStatistics.swap M = (-1 : ℂ) • M := by
  funext x y
  change M y x = (-1 : ℂ) * M x y
  by_cases e : x = y
  · subst y; simp [empty]
  by_cases o : antipode c x = y
  · subst y
    have h := odd (antipode c x) (antipode c x)
    rw [anti, empty] at h
    rw [h, odd, empty]; ring
  obtain ⟨t,ht,u⟩ := List.any_eq_true.mp (cover c x y e o)
  have h := safe t ht x
  rw [of_decide_eq_true u] at h
  linear_combination h

end E8Action.BankBill
