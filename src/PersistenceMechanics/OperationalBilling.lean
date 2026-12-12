import PersistenceMechanics.OperationalClock
import PersistenceMechanics.Service
import Mathlib.Tactic

/-!
# Operational action from owned, clocked operations

An inventory is a finite type of operations, each assigned one tick of a common period,
one owner and a nonnegative price. Time tags must be part of operation identity when the
same registered event occurs at different ticks. The physical inventory (including interface,
record and whole work), its completeness and the owner assignment remain application inputs.

The bridge does not assume a global billing equality. A repeating bounded work-debt ledger
must receive the actual unwrapped phase demand in the same currency and clock, and discharge
exactly the priced operations. The canonical service-balance theorem then forces equality of
cycle totals. Identifying phase with such arriving work is a physical coupling premise, not
a consequence of unitarity, a duration floor or a list of service opportunities.

`OperationalClock.demand` remains the canonical c*K*f expression: operational action per tick.
No coherent phase is selected here, and no bounded phase *modulo* a period suffices.
-/

noncomputable section
namespace PersistenceMechanics.OperationalBilling
open Finset

/-- Supplied complete primitive inventory on a common finite-cycle clock. Ownership is a
function, so every listed operation has exactly one account. Physical completeness is separate. -/
structure Cycle (Op Account : Type*) (period : ℕ) where
  slot : Op → Fin period
  owner : Op → Account
  price : Op → ℝ
  price_nonneg : ∀ op, 0 ≤ price op

namespace Cycle
/-- Combine tagged inventories. The tags prove bookkeeping separation, not physical
disjointness: the application must show the underlying operations were not listed twice. -/
def append {Op₁ Op₂ Account : Type*} {period : ℕ}
    (B₁ : Cycle Op₁ Account period) (B₂ : Cycle Op₂ Account period) :
    Cycle (Op₁ ⊕ Op₂) Account period where
  slot := Sum.elim B₁.slot B₂.slot
  owner := Sum.elim B₁.owner B₂.owner
  price := Sum.elim B₁.price B₂.price
  price_nonneg := by intro op; cases op with
    | inl op => exact B₁.price_nonneg op
    | inr op => exact B₂.price_nonneg op

variable {Op Account : Type*} {period : ℕ}
variable [Fintype Op]
variable (B : Cycle Op Account period)

/-- Operations charged to one owner, including any assigned interface/whole work. -/
def accountOps [DecidableEq Account] (a : Account) : Finset Op := univ.filter fun op => B.owner op = a

/-- Each listed operation has one and only one owner. This is not inventory admission. -/
theorem unique_owner [DecidableEq Account] (op : Op) : ∃! a, op ∈ B.accountOps a := by
  simp [accountOps]

theorem accounts_disjoint [DecidableEq Account] {a b : Account} (hab : a ≠ b) :
    Disjoint (B.accountOps a) (B.accountOps b) := by
  apply Finset.disjoint_left.mpr
  intro op ha hb
  have ha' : B.owner op = a := (Finset.mem_filter.mp ha).2
  have hb' : B.owner op = b := (Finset.mem_filter.mp hb).2
  exact hab (ha'.symm.trans hb')

/-- Priced work in one account over the common period. -/
def accountWork [DecidableEq Account] (a : Account) : ℝ := ∑ op ∈ B.accountOps a, B.price op

/-- Priced operations executed at one tick. Simultaneous operations retain separate identities. -/
def workAt (t : Fin period) : ℝ := ∑ op, if B.slot op = t then B.price op else 0

/-- The common-clock schedule counts each listed operation exactly once per cycle. -/
theorem workAt_total : ∑ t, B.workAt t = ∑ op, B.price op := by
  simp only [workAt]
  rw [Finset.sum_comm]
  simp

/-- Ownership partitions the total without adding an extra parent/interface bill. -/
theorem accounts_total [Fintype Account] [DecidableEq Account] : ∑ a, B.accountWork a = ∑ op, B.price op := by
  simp only [accountWork, accountOps, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- A census bill cannot select temporal order. This retimes a supplied inventory only;
physical implementability of a retiming is not asserted. -/
theorem retiming_total (slot : Op → Fin period) :
    ∑ t, ({B with slot := slot} : Cycle Op Account period).workAt t = ∑ t, B.workAt t := by
  rw [workAt_total, workAt_total]

/-- A uniform admitted primitive price gives c times the operation count, not slot count. -/
theorem uniform_total (c : ℝ) (hc : ∀ op, B.price op = c) :
    ∑ op, B.price op = c * Fintype.card Op := by
  simp [hc, mul_comm]

/-- A bounded repeating debt coupled to phase arrivals forces total priced work per tick.
The unwrapped, common-currency step/link/bound hypotheses are the substantive admission. -/
theorem priced_phase {phase C : ℝ} (hp : 0 < period)
    (q : ℕ → Fin (period + 1) → ℝ)
    (hstep : ∀ n t, q n t.succ = q n t.castSucc + phase - B.workAt t)
    (hlink : ∀ n, q (n+1) 0 = q n (Fin.last period))
    (hbounded : ∀ n, 0 ≤ q n 0 ∧ q n 0 ≤ C) :
    (∑ op, B.price op) / (period : ℝ) = phase := by
  have h := Service.persistent_cycle_service q (fun _ => phase) B.workAt 1 C
    (fun n t => by simpa using hstep n t) hlink hbounded
  rw [B.workAt_total] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul] at h
  have hn : (period : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  apply (div_eq_iff hn).2
  nlinarith [h]

/-- Generic operational-action/phase bridge. It uses the canonical demand and a calibrated
primitive price; it derives the global equality from the local conserved work-debt execution. -/
theorem operational_action_eq_phase {phase C c : ℝ} (hp : 0 < period)
    (hc : ∀ op, B.price op = c) (q : ℕ → Fin (period + 1) → ℝ)
    (hstep : ∀ n t, q n t.succ = q n t.castSucc + phase - B.workAt t)
    (hlink : ∀ n, q (n+1) 0 = q n (Fin.last period))
    (hbounded : ∀ n, 0 ≤ q n 0 ∧ q n 0 ≤ C) :
    OperationalClock.demand c (Fintype.card Op) (1 / (period : ℝ)) = phase := by
  have h := B.priced_phase hp q hstep hlink hbounded
  rw [B.uniform_total c hc] at h
  simpa only [OperationalClock.demand, mul_one_div] using h

/-- A bijection to the actual primitive inventory proves completeness/non-overlap.
The clock and charge equations identify the accounting labels with that execution. -/
theorem workAt_realized {Actual : Type*} [Fintype Actual]
    (realize : Op ≃ Actual) (actualSlot : Actual → Fin period) (actualPrice : Actual → ℝ)
    (hclock : ∀ op, B.slot op = actualSlot (realize op))
    (hcharge : ∀ op, B.price op = actualPrice (realize op)) (t : Fin period) :
    B.workAt t = ∑ a, if actualSlot a = t then actualPrice a else 0 := by
  unfold workAt
  simp_rw [hclock, hcharge]
  exact Equiv.sum_comp realize (fun a => if actualSlot a = t then actualPrice a else 0)

/-- Physical-inventory version of the operational-action bridge. Actual must enumerate
all paid primitives, including baseline and interface/whole work; the equivalence is the
explicit completeness and unique-representation contract, not a coding chosen from a bill. -/
theorem realized_action_eq_phase {Actual : Type*} [Fintype Actual] {phase C c : ℝ}
    (hp : 0 < period) (realize : Op ≃ Actual)
    (actualSlot : Actual → Fin period) (actualPrice : Actual → ℝ)
    (hclock : ∀ op, B.slot op = actualSlot (realize op))
    (hcharge : ∀ op, B.price op = actualPrice (realize op))
    (hc : ∀ op, B.price op = c) (q : ℕ → Fin (period + 1) → ℝ)
    (hstep : ∀ n t, q n t.succ = q n t.castSucc + phase -
      ∑ a, if actualSlot a = t then actualPrice a else 0)
    (hlink : ∀ n, q (n+1) 0 = q n (Fin.last period))
    (hbounded : ∀ n, 0 ≤ q n 0 ∧ q n 0 ≤ C) :
    OperationalClock.demand c (Fintype.card Op) (1 / (period : ℝ)) = phase := by
  apply B.operational_action_eq_phase hp hc q ?_ hlink hbounded
  intro n t
  rw [B.workAt_realized realize actualSlot actualPrice hclock hcharge]
  exact hstep n t

/-- Per-account uniform operation pricing reuses the canonical parentDemand.
Different accounts may have different prices. Physical prices are still calibrated inputs. -/
theorem parent_action_eq_phase [Fintype Account] [DecidableEq Account] {phase C : ℝ} (hp : 0 < period) (c : Account → ℝ)
    (hc : ∀ op, B.price op = c (B.owner op)) (q : ℕ → Fin (period + 1) → ℝ)
    (hstep : ∀ n t, q n t.succ = q n t.castSucc + phase - B.workAt t)
    (hlink : ∀ n, q (n+1) 0 = q n (Fin.last period))
    (hbounded : ∀ n, 0 ≤ q n 0 ∧ q n 0 ≤ C) :
    OperationalClock.parentDemand c (fun a => (B.accountOps a).card)
      (fun _ => 1 / (period : ℝ)) = phase := by
  have hlocal (a : Account) : B.accountWork a = c a * (B.accountOps a).card := by
    unfold accountWork
    calc
      ∑ op ∈ B.accountOps a, B.price op = ∑ _op ∈ B.accountOps a, c a := by
        apply Finset.sum_congr rfl
        intro op hop
        rw [hc, (Finset.mem_filter.mp hop).2]
      _ = c a * (B.accountOps a).card := by simp [mul_comm]
  have h := B.priced_phase hp q hstep hlink hbounded
  rw [← B.accounts_total] at h
  simp only [OperationalClock.parentDemand, OperationalClock.demand, mul_one_div]
  simp_rw [← hlocal]
  simpa only [Finset.sum_div] using h

end Cycle
end PersistenceMechanics.OperationalBilling
