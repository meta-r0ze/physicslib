import E8Constants.CarrierChannels
import E8Constants.CarrierActions
import E8Action.Machine.CarrierParity

/-!
# Is the electric charge a surplus of units?

`E8Action.UnitStock`: if each link holds `N` units at its ends, a place that holds more than its part looks like a charge. Is this the electric charge that E8 already has?

**No.**
* The charge of E8 is a reading of a **label**: the axis and the sign of a carrier (`reading`, `CarrierChannels.electric`). A carrier takes it along when it moves. Its sum is kept since labels are kept (`E8Action.NativeCarrierState.conserved`), and no store at a place pays for it.
* A surplus counts all units alike. `opposite_differ`: **a carrier and its opposite differ by one whole charge, on each axis.** So `no_surplus`: no weight for each unit and no provision turn the count into the charge, not even on one carrier and its opposite.
* The six ways are addresses of the sector of space (`E8Action.PortRegister.port_carrier`), and the charge is read in the other sector. The two have three axes each. That is no reason to take one for the other.

So Gauss ties two registers together, the labels of matter and the units of the links. It is a law and not a name.

**What E8 does say about the units.** `thirds`: its charges are thirds, up to three of them, and one third is there. If a hop writes its charge on the link in whole units, a unit is at most a third. `least_units`: **then a link needs three units or more, if each carrier is to be able to pass it in one hop.** One unit for each link stops the charge `−1`. `full_neutral`: all eight carriers together have no charge.

**Premises.** The placement of the charges on the carriers (`CarrierRepresentation.carrierStandard`). For `least_units`: a hop writes the charge in one step on one link, and carriers with thirds of a charge write too. That a lone carrier with a third hops at all is not derived.
-/

namespace E8Constants.StockCharge
open Finset CarrierRepresentation E8Constants.CarrierChannels

/-- The electric charge of a carrier of the vector class, by its axis and its sign. -/
def reading (v : V) : ℚ := Hypercharge.electric (onLepton v) (positive v)

/-- It is the electric charge of the channels, on each wall. -/
theorem reading_is (c : PacketGaugeActions.Channels) : ∃ v : V, carrierAxis v = axis c ∧ positive v = positiveSign c ∧ reading v = electric c := by
  revert c; decide +kernel

/-- **A carrier and its opposite differ by one whole charge**, on each axis. -/
theorem opposite_differ : ∀ v : V, |reading v - reading (E8Action.CarrierParity.antipode 0 v)| = 1 := by decide +kernel

/-- What a set of full slots reads. -/
def total (S : Finset V) : ℚ := ∑ v ∈ S, reading v

/-- **The electric charge is no surplus.** Take any carrier and its opposite. No weight for each full slot and no provision make the count of the full slots into the electric charge. -/
theorem no_surplus (v : V) (w p : ℚ) : ∃ S ⊆ ({v, E8Action.CarrierParity.antipode 0 v} : Finset V), total S ≠ w * S.card - p := by
  by_contra h
  push Not at h
  have a := h ∅ (empty_subset _)
  have b := h {v} (by simp)
  have c := h {E8Action.CarrierParity.antipode 0 v} (by simp)
  simp only [total, sum_empty, sum_singleton, card_empty, card_singleton, Nat.cast_zero, Nat.cast_one] at a b c
  have := opposite_differ v
  rw [show reading v - reading (E8Action.CarrierParity.antipode 0 v) = 0 by linarith] at this
  simp at this

/-- **All eight together are neutral**, and so is each axis of leptons with its three axes of colour. -/
theorem full_neutral : total univ = 0 := by decide +kernel

/-- **In thirds.** Each charge is a whole number of thirds, at most three, and one and three are there. -/
theorem thirds : (∀ v : V, ∃ k : ℤ, |k| ≤ 3 ∧ reading v = k / 3) ∧ (∃ v, reading v = -1 / 3) ∧ ∃ v, reading v = -1 := by
  have key : ∀ v : V, reading v = 0 / 3 ∨ reading v = (-3) / 3 ∨ reading v = 2 / 3 ∨ reading v = (-1) / 3 := by decide +kernel
  refine ⟨fun v => ?_, by decide +kernel, by decide +kernel⟩
  rcases key v with h | h | h | h
  · exact ⟨0, by norm_num, by rw [h]; norm_num⟩
  · exact ⟨-3, by norm_num, by rw [h]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [h]; norm_num⟩
  · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩

/-- A charge of `k` units takes `k` along. There is a share of the link that lets it pass exactly if the link has as many units as the charge. -/
theorem passes_iff (N k : ℤ) : (∃ u, 0 ≤ u ∧ u ≤ N ∧ 0 ≤ u - k ∧ u - k ≤ N) ↔ |k| ≤ N := by
  rw [abs_le]
  constructor
  · rintro ⟨u, a, b, c, e⟩; omega
  · rintro ⟨a, b⟩
    exact ⟨max 0 k, by omega, by omega, by omega, by omega⟩

/-- **So with units of a third a link needs three units**, if each carrier is to be able to pass it in one hop. Fewer stop the charge `−1`. No coarser unit counts all the charges. -/
theorem least_units (N : ℤ) : (∀ v : V, ∀ k : ℤ, reading v = k / 3 → ∃ u, 0 ≤ u ∧ u ≤ N ∧ 0 ≤ u - k ∧ u - k ≤ N) ↔ 3 ≤ N := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := thirds.2.2
    have := (passes_iff N (-3)).1 (h v (-3) (by rw [hv]; norm_num))
    simpa using this
  · intro h v k e
    obtain ⟨m, hm, em⟩ := thirds.1 v
    have : k = m := by have := e.symm.trans em; field_simp at this; exact_mod_cast this
    exact (passes_iff N k).2 (this ▸ hm.trans h)

end E8Constants.StockCharge
