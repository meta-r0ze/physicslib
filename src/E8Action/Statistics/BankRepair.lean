import E8Action.Machine.RootMaintenance
import E8Action.Machine.SiteSeparation

/-!
# One root event can repair two things at once

A reflection in a root swaps two pairs of slots of one bank, and the two pairs are opposite. Put a fault and its clean record in each pair (`RootMaintenance`).

* `read`: the two jobs keep four bits that can be read apart. `serves`: **one reflection does both.** `needed`: to do nothing does not.

So two jobs do not need two events. `ReferenceMaintenance` gives each job an event of its own, and in one bank that is a premise. With a price for each event one is paid, and with a price for each fault two.
-/

namespace E8Action.BankRepair
open CarrierWeyl CarrierParity RootMaintenance SiteSeparation
abbrev Bits := Bool × Bool

/-- Two disjoint maintenance cells in the same vector bank. -/
def packed (a b : Bits) (x : CarrierEvents.Carrier 0) : Bool :=
  encode 0 0 (axisLabel 0) a x || encode 0 0 (antipode 0 (axisLabel 0)) b x

/-- Neither job overwrites any bit of the other. -/
theorem read : ∀ a b : Bits,
    (packed a b (axisLabel 0), packed a b (axisLabel 1)) = a ∧
    (packed a b (antipode 0 (axisLabel 0)), packed a b (antipode 0 (axisLabel 1))) = b := by
  decide +kernel

/-- One native reflection performs both swaps, including for two
simultaneous discrepancies with clean records. -/
theorem serves (a b : Bits) :
    packed a.swap b.swap = fun x => packed a b (simple 0 0 x) := by
  funext x
  unfold packed
  rw [show a.swap = (a.2,a.1) by rfl, show b.swap = (b.2,b.1) by rfl,
    encode_swap _ _ _ (by decide +kernel) a, encode_swap _ _ _ (by decide +kernel) b]

theorem needed : packed (true,false) (true,false) ≠ packed (false,true) (false,true) := by
  intro e
  have h := congrFun e (axisLabel 0)
  exact (by decide +kernel : packed (true,false) (true,false) (axisLabel 0) ≠
    packed (false,true) (false,true) (axisLabel 0)) h
end E8Action.BankRepair
