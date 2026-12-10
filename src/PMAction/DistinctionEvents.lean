import Mathlib.Tactic

/-!
# Distinction events: what a coincidence of two identical carriers costs

Identical carriers are antisymmetric under exchange (`CarrierStatistics`). A pair of them that may
share a point (its state is symmetric in space) must be told apart there by a label the composite
holds (PersistenceMechanics `StateIdentity`: what a record can see is what it holds). Reading rule
under test (PMAction TODO, "Held readings of a composite of identical carriers"): **every
coincidence of two identical carriers costs one distinction event, priced by the cheapest label the
composite holds that tells them apart.**

* Electrons (no colour). A same-spin pair is antisymmetric in space and never coincides; an
  opposite-spin pair coincides and is told apart by spin. So a spin split `up, down` has `up·down`
  distinction events (`electronEvents`), and the pairs split as
  `C(up + down, 2) = C(up, 2) + C(down, 2) + up·down` (`pairs_split`): maximizing the same-spin pairs
  is minimizing the events. That is PMAtoms `HundRule` (`sameSpinPairs`) read as this rule.
* Three quarks in a colour singlet. Colour is antisymmetric, so every pair coincides; spin–flavour
  is symmetric, so a pair is spin 0 and flavour-antisymmetric (told apart by spin and flavour, which
  the composite holds) or spin 1 and flavour-symmetric (told apart only by colour, which a singlet
  reads only through its reference). The spin-1 pairs of a total spin `S` number
  `(2S(S+1) − 9/2 + 9)/4` (`spinOnePairs`, from `Σ σᵢ·σⱼ` with `+1` per triplet and `−3` per
  singlet): `3/2` at `S = 1/2` and `3` at `S = 3/2` (`spinOnePairs_half`,
  `spinOnePairs_threeHalves`). If a colour distinction costs more than a spin distinction, the
  `S = 3/2` state pays `3/2` more costly pairs (`decuplet_minus_octet`): the Δ above the N.

* Two nucleons in one link (PMAtoms `IsospinLedger`, downstream). A like pair coincides and only
  spin tells it apart: only the antisymmetric spin states persist, `C(2, 2) = 1` of `2·2 = 4`
  (`IsospinLedger.likePersistingStates_eq_antisymmetric`, `PersistenceMechanics.PairStates`). An
  unlike pair is told apart by isospin: all four persist. Where no held label tells a coincident pair
  apart, the pair does not persist (the electron and like-nucleon spin triplets): the rule's zero.
* The orientation orbit (PMHadrons `HadronForm`, downstream). Two orientations of a part's cover
  are one state when no held reading tells them apart: a closed composite's coherent binding
  reverses both every refresh (`HadronForm.heldReading_forced`, `closed_cover_returns`): orbit 2.

The prices are not fixed here. Comparison (`tools/baryon_distinction_count.py`): with each pair's
price scaled by `1/(mᵢmⱼ)` at the parts' shares and Δ − N as the one input, Σ − Λ, Σ* − Σ and
Ξ* − Ξ come out within 2–13%.
-/

namespace PMAction.DistinctionEvents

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

/-- Three carriers in a colour singlet: the spin-1 (costly) pairs at total spin `S = twoS/2`. -/
def spinOnePairs (twoS : ℕ) : ℚ := ((twoS : ℚ) * ((twoS : ℚ) + 2) / 2 - 9 / 2 + 9) / 4

theorem spinOnePairs_half : spinOnePairs 1 = 3 / 2 := by norm_num [spinOnePairs]

theorem spinOnePairs_threeHalves : spinOnePairs 3 = 3 := by norm_num [spinOnePairs]

/-- **The decuplet state pays `3/2` more costly pairs than the octet state.** -/
theorem decuplet_minus_octet : spinOnePairs 3 - spinOnePairs 1 = 3 / 2 := by
  norm_num [spinOnePairs]

end PMAction.DistinctionEvents
