import Mathlib.Tactic

/-!
# Distinction events: Pauli coincidence of identical carriers

Identical carriers are antisymmetric under exchange (`CarrierStatistics`). A pair of them that may
share a point (its state is symmetric in space) must be told apart there by a label the composite
holds (PersistenceMechanics `StateIdentity`: what a record can see is what it holds). Where no held
label tells a coincident pair apart, the pair does not persist.

* Electrons. A same-spin pair is antisymmetric in space and never coincides; an opposite-spin pair
  coincides and is told apart by spin. So a spin split `up, down` has `up·down` distinction events
  (`electronEvents`), and the pairs split as `C(up + down, 2) = C(up, 2) + C(down, 2) + up·down`
  (`pairs_split`): maximizing the same-spin pairs is minimizing the events. That is PMAtoms
  `HundRule` (`sameSpinPairs`) read as this count.
* Two nucleons in one link (PMAtoms `IsospinLedger`, downstream). A like pair coincides and only
  spin tells it apart: only the antisymmetric spin states persist, `C(2, 2) = 1` of `2·2 = 4`
  (`IsospinLedger.likePersistingStates_eq_antisymmetric`, `PersistenceMechanics.PairStates`). An
  unlike pair is told apart by isospin: all four persist.
* The orientation orbit (HadronsSubstrate `HadronForm`, downstream): a closed composite's coherent binding
  reverses both cover orientations every refresh, so no held reading tells them apart
  (`HadronForm.heldReading_forced`, `closed_cover_returns`): orbit 2.

The hadron spin steps (N–Δ, Σ–Λ, ρ–π) are not distinction events: they are counted by pair spin
alignment, for any pair, identical or not (`PairSpin`; a q q̄ pair is never identical, yet ρ ≠ π).
-/

namespace E8Action.DistinctionEvents

/-- **The pairs of a spin split**: same-spin pairs plus opposite-spin pairs. -/
theorem pairs_split (u d : ℕ) : (u + d).choose 2 = u.choose 2 + d.choose 2 + u * d := by
  have h : (((u + d).choose 2 : ℕ) : ℚ) = ((u.choose 2 + d.choose 2 + u * d : ℕ) : ℚ) := by
    push_cast [Nat.cast_choose_two]
    ring
  exact_mod_cast h

/-- Electrons: the distinction events of a spin split, one per opposite-spin pair. -/
def electronEvents (u d : ℕ) : ℕ := u * d

/-- **Fewer events is more same-spin pairs**, at a fixed number of electrons. -/
theorem electronEvents_eq (u d : ℕ) :
    electronEvents u d = (u + d).choose 2 - (u.choose 2 + d.choose 2) := by
  unfold electronEvents
  rw [pairs_split, Nat.add_sub_cancel_left]

end E8Action.DistinctionEvents
