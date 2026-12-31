import HadronConstants.CompositeTemplate
import HadronConstants.SpinFlip

/-!
# What does one s cost a whole, if the spins are taken out?

The rows give an s one `strangeStep` in the Λ and two in a kaon (`two_in_kaon`). Is it dearer in a kaon, or is a part of this bill not the bill of the s?

A row has three systems (`ThreeSystems`): the room A, the record B with its spins, and the interface C. In the Λ the two light quarks have spin zero together, as in the anchor of the nucleon, and the s feels no spin of theirs. So the Λ less the nucleon has no part of B in it (`lambda_clean`). **In the kaon this is not so.** The spin price of the pion is that of two light quarks, and that of the kaon is smaller by the ratio `r`. So the kaon less the pion has a part of B in it, `3 (1 − r)` units (`kaon_mixed`).

* `average`: three parts of the whole with spin one and one part of that with spin zero have no part of B, for each `r` and each unit.
* `one_cost`: **so there is a test with no spin price in it**: `(3 K* + K)/4 − (3 ρ + π)/4` has to be the same as `Λ − N`, if one s costs each whole the same in A and C.

**What is measured** (by hand, in electron masses, no input): `349` for the mesons and `346` for the baryons. The width of the ρ makes the first one uncertain by one or two. So an s costs a whole the same in both, about `347`, and **the second step in the rows of the kaons stands in the place of the spins.** It belongs to B and not to A.

**Two rows for one kaon** (`two_rows`). `CompositeTemplate.row` has two steps and the draft content, and it fits. `SpinFlip.meson` has one step and the spins, and it is `30` too low. By the mean over the spins the second has the right parts. Its miss is in the price of the spins of the light pair: `ρ − π` is `9` lines there, `621` MeV, and `637` is measured.

**Premises.** The price of a pair of spins is one unit times the product of two ratios (`CompositeTemplate.spin`), and the unit is the same for all wholes of one kind.
-/

noncomputable section
namespace HadronConstants.StrangeCost
open HadronSubstrate HadronAction.HadronForm Composite CompositeTemplate

/-- **The rows have one step for the Λ and two for a kaon.** -/
theorem two_in_kaon : hold lambda0 + (if Closes lambda0 then 0 else lineCost lambda0) = (CausalCone.causalCone : ℝ) + strangeStep ∧
    hold kaon0 + (if Closes kaon0 then 0 else lineCost kaon0) = (E8Substrate.E8Values.chi : ℝ) * E8Substrate.geometricIndex + 2 * strangeStep := by
  constructor
  · simp only [hold, lambda0_closes, lineCost, lineParts_lambda0, ↓reduceIte, Nat.cast_one, one_mul, add_zero]
  · simp only [hold, kaon0_open, lineCost, lineParts_kaon0, ↓reduceIte, Nat.cast_one, one_mul]
    ring

/-- The spins of a light pair with spin one or zero, and of a pair of one light quark and one s. -/
def lightPair (r : ℝ) (one : Bool) : SpinSector := ⟨r, if one then 1 else -3, 0, 0⟩
def strangePair (r : ℝ) (one : Bool) : SpinSector := ⟨r, 0, if one then 1 else -3, 0⟩

/-- **The mean over the spins has no ratio in it**, and it is the same for both pairs. -/
theorem average (base r : ℝ) : (3 * withSpin base false (strangePair r true) + withSpin base false (strangePair r false)) / 4 =
      (3 * withSpin base false (lightPair r true) + withSpin base false (lightPair r false)) / 4 := by
  simp only [withSpin, spin, strangePair, lightPair, Bool.false_eq_true, ↓reduceIte]
  push_cast; ring

/-- **The Λ less the nucleon has no spin price in it.** In both the light spins add up to `−3`. -/
theorem lambda_clean (baseN baseL r : ℝ) : withSpin baseL true ⟨r, -3, 0, 0⟩ - withSpin baseN true ⟨r, -3, 0, 0⟩ = baseL - baseN := by
  simp only [spin_anchor]

/-- **The kaon less the pion has one**: three units times `1 − r`. -/
theorem kaon_mixed (baseP baseK r : ℝ) : withSpin baseK false (strangePair r false) - withSpin baseP false (lightPair r false) =
    baseK - baseP + E8Action.PairSubRecord.unitPrice E8Action.PairSubRecord.quarkAntiquarkPairStates Units.line 1 1 * (3 * (1 - r)) := by
  simp only [withSpin, spin, strangePair, lightPair, Bool.false_eq_true, ↓reduceIte]
  push_cast; ring

/-- **The test.** If one s adds `L` to the base of each whole, the means over the spins of the mesons differ by what the Λ has over the nucleon. -/
theorem one_cost (baseP baseN L r : ℝ) :
    (3 * withSpin (baseP + L) false (strangePair r true) + withSpin (baseP + L) false (strangePair r false)) / 4 -
      (3 * withSpin baseP false (lightPair r true) + withSpin baseP false (lightPair r false)) / 4 =
    withSpin (baseN + L) true ⟨r, -3, 0, 0⟩ - withSpin baseN true ⟨r, -3, 0, 0⟩ := by
  rw [lambda_clean, average]
  simp only [withSpin]
  ring

/-- **The two rows of the kaon differ by one step against the spins**: `K⁰` by the template has two steps, and by the spins it has one and `27/4` lines times `1 − r`. -/
theorem two_rows : SpinFlip.meson 0 (-3) 0 1 = SpinFlip.pion + strangeStep + 27 / 4 * Units.line * (1 - SpinFlip.strangeRatio) := SpinFlip.kaon_eq

end HadronConstants.StrangeCost
