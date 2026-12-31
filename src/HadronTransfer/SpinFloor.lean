import HadronTransfer.Contact
import HadronConstants.NucleonLedger
import HadronConstants.CompositeMasses

/-!
# Two nucleons keep apart, whoever pays the spin exchange

`exceeds`: six quarks at one place have `81/2` lines of spin exchange with spins alike, and `69/2` with spin zero. **The smaller one is more than two whole cones.**
* `included`: the exchange is in the row of each nucleon. The six then cost more than the two rows, **with `7` lines to spare for all credits** that the one record may have.
* `additional`: the exchange is on top of each row. It still costs more, if the one record saves the row of a neutron.

Both have the same six quarks, so a rate that all their states share drops out (`HadronAction.CommonRate`). **What is left of the exchange is `51/2` lines more, or `63/2`.** The two readings only differ in what the rows are taken to have.

**Which zero is right?** (`pion`) A pair with spin zero turns no phase in an exchange, so it pays nothing. The signed form gives the pion a price below zero. It is for differences between wholes with the same pairs, where its zero drops out.

**Does a reservation do it?** (`allowance`) If each baryon has a fixed amount of exchange free of charge, the gap from the nucleon to the Δ is `9/2` lines only if that amount is `9/2` lines or less. So the nine lines are not paid ahead in both.

**Premises.** The price of a flip, and that the exchange of a pair is a term of the total. All six quarks are at one place. With the price of a link in `E8Action.ColourPrice` they would not stay there (`HadronAction.Together`), and three lines for a flip are not derived (`HadronAction.ReturnRate`).
-/

noncomputable section
namespace HadronTransfer.SpinFloor
open HadronSubstrate.Units HadronConstants NucleonLedger E8Substrate.E8Values
open E8Action.PairSpin E8Action.PairSubRecord

theorem size : 135 < line ∧ line < 136 := by
  unfold line
  rw [Delta_eq]
  norm_num
  constructor <;> linarith [Real.pi_gt_d4,Real.pi_lt_d2]

/-- A supplied common allowance. Another reading charges every visit. -/
theorem allowance (b : ℝ) :
    spinOccupation 3 - min b (spinOccupation 3) -
      (spinOccupation 1 - min b (spinOccupation 1)) =
        spinOccupation 3 - spinOccupation 1 ↔ b ≤ spinOccupation 1 := by
  have gt : spinOccupation 1 < spinOccupation 3 := by
    rw [delta_spin_occupation,nucleon_spin_occupation]
    change 9 * line > 9/2 * line
    linarith [size.1]
  by_cases h : b ≤ spinOccupation 1
  · rw [min_eq_left h, min_eq_left (h.trans gt.le)]
    exact iff_of_true (by ring) h
  rw [min_eq_right (le_of_not_ge h)]
  have u := lt_min (lt_of_not_ge h) gt
  constructor <;> intro e <;> linarith

/-- The spin-0 pion pays zero gross exchange. A signed offset alone
would put its nine-return account below zero. -/
theorem pion :
    (alignedPairs 0 2 : ℝ) * flipPrice quarkAntiquarkPairStates line 1 1 = 0 ∧
    ((pairUnits 0 2 : ℝ)/4) * flipPrice quarkAntiquarkPairStates line 1 1 < 0 := by
  rw [pion_aligned, pair_singlet, quarkAntiquarkPairStates_eq]
  norm_num [flipPrice]
  linarith [size.1]

/-- Add back the two separated occupations to recover the gross
six-part exchange. The lighter channel alone exceeds two cones. -/
theorem exceeds :
    let a := (Contact.extra 5 (-3) (-3) 3 6 : ℝ) * line + 2 * spinOccupation 1
    let b := (Contact.extra 3 (-3) (-5) 3 6 : ℝ) * line + 2 * spinOccupation 1
    a = 81/2 * line ∧ b = 69/2 * line ∧ 2 * (43:ℝ)^2 < b ∧ b < a := by
  dsimp only
  rw [(Contact.channels 3 6).1, (Contact.channels 3 6).2, nucleon_spin_occupation]
  rw [← show line = Real.pi * (Delta : ℝ) from rfl]
  push_cast
  refine ⟨by ring,by ring,?_,?_⟩ <;> linarith [size.1]

/-- **The exchange is in the rows.** `other` is all else that the one record pays, less its credits. It may be `7` lines below zero. -/
theorem included {other : ℝ} (credits : -(7 * line) ≤ other) :
    CompositeMasses.proton + CompositeMasses.neutron < 69/2 * line + other := by
  linarith [size.1,CompositeMasses.proton_value.2,CompositeMasses.neutron_value.2]

/-- For an additional charge, compare with the separated rows plus
both spin charges. The allowed saving is at most one neutron row. -/
theorem additional {saving : ℝ} (h : saving ≤ CompositeMasses.neutron) :
    2 * spinOccupation 1 + saving < 69/2 * line := by
  rw [nucleon_spin_occupation]
  change 2 * (9/2 * line) + saving < 69/2 * line
  linarith [size.1,CompositeMasses.neutron_value.2]
end HadronTransfer.SpinFloor
