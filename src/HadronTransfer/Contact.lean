import E8Action.PairSubRecord

/-!
# The spin exchange of six quarks at one place

A pair of quarks with spins alike pays one line for each valid return of its colour (`HadronAction.ExchangePhase.flip_price`).

* `returns`: **a pair that is symmetric in colour has six returns**, by the rule that gives three for the other kind. `reads_axis`: a reading that tells the colours apart would have one.
* `bills`: beyond two nucleons apart, the exchange is `63/2` lines more for spins alike and `51/2` more for spin zero. The numbers `5, −3, −3` and `3, −3, −5` are the sums of the exchanges of spin, of colour and of both over the 15 pairs. They are by number (`tools/six_quarks.py`).
* `offset`: `HadronConstants.SpinFlip` writes the spin price from a zero that is `3/4` of a flip lower for each pair. **This is a difference between wholes with the same number of pairs, and no price.** Six quarks have 15 pairs and two nucleons 6, so there it would be a credit that nothing pays.

**Premises.** The price of a flip (SCOPE, "Pair flip pricing"), and that the 15 pairs add up. They do if the exchange of a pair is a term of the total (`HadronAction.SpinRate.rate_adds`).
-/

namespace HadronTransfer.Contact
open PersistenceMechanics.PairStates PersistenceMechanics.StateIdentity
open E8Action.PairSpin E8Action.PairSubRecord

/-- One representative of each symmetric colour pair, including equal colours. -/
def symColours : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p => p.1 ≤ p.2

theorem basis : symColours.card = symmetricStates colours ∧
    symmetricStates colours = 6 ∧ quarkPairColours.card = 3 := by decide +kernel

theorem returns {H : Type} [DecidableEq H] (read : Fin 3 × Fin 3 → H)
    (r : Fin 3 × Fin 3) (hr : r ∈ symColours)
    (blind : ∀ x ∈ symColours, read x = read r) :
    (validReturns read symColours r).card = 6 := by
  rw [held_on_all_colours read symColours r hr blind, basis.1, basis.2.1]

example : (validReturns (fun _ => ()) symColours (0,0)).card = 6 :=
  returns _ _ (by decide +kernel) (by intros; rfl)

theorem reads_axis : (validReturns id symColours (0,0)).card = 1 := by
  rw [whole_reading_singleton _ _ (by decide +kernel), Finset.card_singleton]

/-- Projection onto aligned spin and colour parity. The arguments
are sums of spin, colour and joint transpositions on the same state. -/
def projected (s c sc : ℚ) : ℚ := (15 + s + c + sc) / 4

theorem split (s c sc : ℚ) :
    projected s c sc + projected s (-c) (-sc) = (15+s)/2 := by
  unfold projected; ring

/-- Supplied additive price for every aligned pair. A price on a
collective spin instead does not follow from the pair sums. -/
def extra (s c sc : ℚ) (a b : ℚ) :=
  projected s (-c) (-sc) * a + projected s c sc * b - 2 * alignedPairs 1 3 * a

theorem channels (a b : ℚ) :
    extra 5 (-3) (-3) a b = (7*a+7*b)/2 ∧
    extra 3 (-3) (-5) a b = (7*a+5*b)/2 := by
  rw [extra,extra,nucleon_aligned]
  unfold projected
  constructor <;> ring

theorem bills :
    projected 5 (-3) (-3) = 7/2 ∧ projected 3 (-3) (-5) = 5/2 ∧
    projected 5 3 3 = 13/2 ∧ projected 3 3 5 = 13/2 ∧
    extra 5 (-3) (-3) quarkPairStates (symmetricStates colours) = 63/2 ∧
    extra 3 (-3) (-5) quarkPairStates (symmetricStates colours) = 51/2 ∧
    pairUnits 2 6 = -5 ∧ pairUnits 0 6 = -9 ∧ 2 * pairUnits 1 3 = -6 := by
  norm_num [projected, extra, nucleon_aligned, quarkPairStates_eq, basis.2.1, pairUnits]

/-- Subtracting three quarters of the return weight on every pair
changes the comparison because there are more pairs in contact. -/
theorem offset :
    let offset : ℚ := (3/4) * ((9*3 + 6*6) - 6*3)
    63/2 - offset = -9/4 ∧ 51/2 - offset = -33/4 := by norm_num
end HadronTransfer.Contact
