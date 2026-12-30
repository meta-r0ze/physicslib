import HadronSubstrate.ColourNames

/-!
# Two nucleons at one place

Six quarks are at one place in one bank, two at each colour. Which joint states are there? The registers hold what is at each colour (`HadronSubstrate.ColourNames`). The answer depends on one thing: **what is a slot?**

| A slot is | At one colour | Joint states that do not show colour | Which pairs |
| --- | --- | --- | --- |
| A colour, u or d, and a spin | Two of four contents | `56` (`spin_in_slot`) | All |
| A colour, and u or d. The spin is what the slot holds | One u and one d, each with a spin | `20` (`spin_in_content`) | **Proton with neutron only** |

* `no_two_alike`: in the second case two protons can not be at one place, and no two neutrons. Four u quarks have three slots. This does not need the sign of an exchange, only that a slot holds one content.
* `mixed_fits`: a proton and a neutron fit, three u and three d. So do three quarks of one kind, as in Δ.

**With spin in the slot nothing shuts two nucleons out**, and what keeps them apart has to be a price.

`E8Action.NativeCarrierState.Config` gives one content to each place and label, and leaves open what a content is. Spin is no label of a carrier there (`ParticleSubstrate.TypedModes`).

**The two open questions are one** (`content_needs_whole`). Let each carrier move by itself, by hops that turn its spin by a matrix for each of the three directions of space, as the hops of the silent roots do. If then no two carriers are ever at one label, whatever their spins, there is no state of two carriers at all. So **if each carrier has its own part of a move, spin is in the slot**. Spin can be content in the two rules that never try such a part: a root event that moves the whole bank, and a full slot that blocks (`E8Action.SameOperation`).

`E8Action.DistinctionEvents` takes two electrons with opposite spins at one place, told apart by the spin. This is spin in the slot.

**Premises.** Both nucleons use one bank. A relabeling of the colours gives the record back. The number `56` counts states that no exchange of two colours changes. If each carrier turns by itself there are fewer, since turns of the colours by a part of an exchange count too.
-/

namespace HadronTransfer.OnePlace

/-- Two of the four contents at each colour. -/
theorem spin_in_slot : Fintype.card (Sym (Fin (Nat.choose 4 2)) 3) = 56 := by
  rw [Sym.card_sym_eq_choose]; decide

/-- A spin for the u and a spin for the d at each colour. -/
theorem spin_in_content : Fintype.card (Sym (Bool × Bool) 3) = 20 := by
  rw [Sym.card_sym_eq_choose]; decide

/-- Quarks of one kind at one place, if the spin is no part of the slot: each one has a colour, and no two the same. -/
def Fits (n : ℕ) : Prop := ∃ colour : Fin n → Fin 3, Function.Injective colour

theorem fits_iff (n : ℕ) : Fits n ↔ n ≤ 3 := by
  constructor
  · rintro ⟨c, h⟩
    simpa using Fintype.card_le_of_injective c h
  · exact fun h => ⟨Fin.castLE h, Fin.castLE_injective h⟩

/-- **Two protons do not fit, and two neutrons do not.** Two protons have `2 + 2` u quarks, and two neutrons have `2 + 2` d quarks. -/
theorem no_two_alike : ¬ Fits (2 + 2) := by rw [fits_iff]; norm_num

/-- **A proton and a neutron fit**, with `2 + 1` u and `1 + 2` d. Three of one kind fit too. -/
theorem mixed_fits : Fits (2 + 1) ∧ Fits (1 + 2) := by simp only [fits_iff]; norm_num

/-- **Spin as content does not go with carriers that move each by itself.** `Ψ a b s t` has a carrier at `a` with the spin `s` and
one at `b` with `t`. A place gets a part from `a` and a part from `b`. In the four rows the part from `b` has its spin as it is, or
turned by `σ_z`, `σ_x` or `σ_y`, one for each direction of space (for `σ_y` a factor `i` is left out). If the place is never taken twice, for all spins, then `Ψ` is zero there. -/
theorem content_needs_whole {X : Type*} (Ψ : X → X → Bool → Bool → ℂ) (a b : X)
    (plain : ∀ s t, Ψ a b s t + Ψ b a s t = 0)
    (z : ∀ s t, (if t then -1 else 1) * Ψ a b s t + (if s then -1 else 1) * Ψ b a s t = 0)
    (x : ∀ s t, Ψ a b s (!t) + Ψ b a (!s) t = 0)
    (y : ∀ s t, (if t then 1 else -1) * Ψ a b s (!t) + (if s then 1 else -1) * Ψ b a (!s) t = 0) : Ψ a b = 0 := by
  have z1 := z false true
  have z2 := z true false
  have x1 := x false true
  have x2 := x true false
  have y1 := y false true
  have y2 := y true false
  norm_num at z1 z2 x1 x2 y1 y2
  funext s t
  cases s <;> cases t <;> simp only [Pi.zero_apply]
  · linear_combination (x1 + y1) / 2
  · linear_combination (plain false true - z1) / 2
  · linear_combination (plain true false + z2) / 2
  · linear_combination (x2 - y2) / 2

/-- **With two directions of space one state is left.** So it takes all three. -/
theorem two_directions : ∃ Ψ : Bool → Bool → Bool → Bool → ℂ, Ψ false true ≠ 0 ∧
    (∀ s t, Ψ false true s t + Ψ true false s t = 0) ∧
    (∀ s t, (if t then -1 else 1) * Ψ false true s t + (if s then -1 else 1) * Ψ true false s t = 0) ∧
    ∀ s t, Ψ false true s (!t) + Ψ true false (!s) t = 0 := by
  refine ⟨fun a _ s t => if s = t then (if a then -1 else 1) else 0, fun h => ?_, ?_, ?_, ?_⟩
  · simpa using congrFun (congrFun h false) false
  all_goals intro s t; cases s <;> cases t <;> simp

end HadronTransfer.OnePlace
