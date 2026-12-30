import HadronTransfer.Contact
import HadronTransfer.JointCover
import HadronConstants.CompositeMasses

/-!
# Two nucleons at one place: which three is a nucleon, and what the place costs

**1. Nothing says which three is a nucleon** (`share`). Take any three of six alike quarks in a colourless whole. They are colourless with the weight `1/5`. **This holds near and far, so by itself it does not tell one whole from two.** The place does that: apart, the three at one place are colourless with the weight one (`by_place`). At one place no place tells the quarks apart. The state does not tell them apart either, since each channel has exactly one (`tools/six_quarks.py`). A record with colour does not persist (`ParticleAction.ColourConfinement.recordPersists_iff`), so at one place the six are one record.

**2. The place costs more than a whole nucleon can save** (`repels`). One record may save things that the second nucleon pays for. Let it save the whole row of a nucleon. The spin exchange still costs more, in both channels. So the exact bill of the one record is not needed for the sign.

`repels_from_two`: the sign stays the same if a pair that is symmetric in colour has two returns or more. By the rule it has six.

**Premises.** Those of `Contact`. Each carrier hops by itself. The six are in one common orbit. For `repels`, the exchange is paid on top of the hold, and what one record saves is at most the row of a nucleon. `HadronTransfer.SpinFloor.included` has the same sign with the exchange inside the rows.
-/

namespace HadronTransfer.OneWhole
open HadronSubstrate HadronSubstrate.Units HadronConstants E8Substrate.E8Values

/-- The sum of the exchanges of colour over the 15 pairs of a colourless six: two columns more or less for each box of three rows of two. -/
theorem colour_sum : ∑ row : Fin 3, ∑ col : Fin 2, ((col.val : ℤ) - row.val) = -3 := by decide

/-- **A given three of the six is colourless with the weight `1/5`.** `one`, `eight` and `ten` are the weights of the three kinds of
colour of three quarks. Their exchanges add up to `−3`, `0` and `3`. All 15 pairs are alike, and three quarks have 3 of them. Three quarks of the
kind `ten` do not go with three others to a colourless whole. The sum `−3` is that of every colourless six (`colour_sum`), so this does not depend on the place. -/
theorem share (one eight ten : ℚ) (all : one + eight + ten = 1) (sums : -3 * one + 0 * eight + 3 * ten = 3 * (-3 / 15)) (no_ten : ten = 0) :
    one = 1 / 5 ∧ eight = 4 / 5 := by
  subst no_ten
  constructor <;> linarith

/-- Two nucleons apart, and three quarks picked by number. In 2 of the 20 ways they are one nucleon. In the other 18 two are from one nucleon and one is from the other:
the pair gives `−1` and each of the two mixed pairs gives `1/3`. **The mean is that of `share`, while the three at one place have the weight one.** -/
theorem by_place : (2 / 20 : ℚ) * (-3) + 18 / 20 * (-1 + 1 / 3 + 1 / 3) = 3 * (-3 / 15) := by norm_num

/-- What the exchange costs more, in lines, if a pair symmetric in colour has `n` returns: spins alike, and spin zero. -/
def more (n : ℚ) : ℚ × ℚ := (Contact.extra 5 (-3) (-3) 3 n, Contact.extra 3 (-3) (-5) 3 n)

theorem more_is (n : ℚ) : more n = ((21 + 7 * n) / 2, (21 + 5 * n) / 2) := by
  simp only [more, (Contact.channels 3 n).1, (Contact.channels 3 n).2, Prod.mk.injEq]
  constructor <;> ring

theorem line_low : (135 : ℝ) < line := by
  unfold line
  rw [Delta_eq]
  have := Real.pi_gt_d4
  norm_num
  linarith

/-- **Two nucleons at one place cost more than apart**, also if the one whole saves the row of a nucleon. -/
theorem repels_from_two {n : ℚ} (hn : 2 ≤ n) :
    CompositeMasses.neutron < ((more n).1 : ℝ) * line ∧ CompositeMasses.neutron < ((more n).2 : ℝ) * line := by
  have l := line_low
  have m : CompositeMasses.neutron < 1839 := CompositeMasses.neutron_value.2.trans (by norm_num)
  have q : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [more_is]
  push_cast
  constructor <;> nlinarith

/-- With the six returns that the rule gives. -/
theorem repels : CompositeMasses.neutron < ((63 / 2 : ℚ) : ℝ) * line ∧ CompositeMasses.neutron < ((51 / 2 : ℚ) : ℝ) * line := by
  have h := repels_from_two (n := 6) (by norm_num)
  rw [more_is] at h
  norm_num at h ⊢
  exact h

end HadronTransfer.OneWhole
