import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Find

/-!
# Selection needs a price floor

Economy ranks options by persistence: the cheapest persisting option is the most persistent. Rank
only the options that persist, with a price on each.

* `no_minimum_of_undercut`: if every persisting option is undercut by a cheaper persisting one, no
  option is selected.
* `undercut_of_no_floor`: with positive prices that come arbitrarily close to `0`, every persisting
  option is undercut. So on a continuum of prices with no floor, Economy selects nothing.
* `floor_selects`: with a floor `f` on persisting prices, an option at `f` is selected.
* `selected_eq_floor_of_surplus_undercut`: selection attains a lower floor if every strict
  surplus has a cheaper persisting alternative; that alternative is an additional premise.
* `discrete_selects`: if prices are whole multiples of a unit `u > 0`, a selection exists as soon as
  one option persists.

The same shape gives Toll (a positive duration floor excludes Zeno schedules,
`Pillars.zeno_without_toll`): a persisting system needs discrete prices. Substrate-independent;
PMAction `PersistingSelection` applies it to the wire's light modes.
-/

namespace PersistenceMechanics.FloorSelection

variable {O : Type*} (Persisting : O → Prop) (price : O → ℝ)

/-- An option is selected: it persists and no persisting option is cheaper. -/
def Selected (o : O) : Prop := Persisting o ∧ ∀ o', Persisting o' → price o ≤ price o'

/-- **Undercut everywhere, nothing is selected.** -/
theorem no_minimum_of_undercut
    (h : ∀ o, Persisting o → ∃ o', Persisting o' ∧ price o' < price o) :
    ¬ ∃ o, Selected Persisting price o := by
  rintro ⟨o, ho, hmin⟩
  obtain ⟨o', ho', hlt⟩ := h o ho
  exact absurd (hmin o' ho') (not_le.mpr hlt)

/-- **No floor: every persisting option is undercut.** -/
theorem undercut_of_no_floor (hpos : ∀ o, Persisting o → 0 < price o)
    (hsmall : ∀ ε, 0 < ε → ∃ o, Persisting o ∧ price o < ε) :
    ∀ o, Persisting o → ∃ o', Persisting o' ∧ price o' < price o :=
  fun o ho => hsmall (price o) (hpos o ho)

/-- **A continuum of positive prices with no floor selects nothing.** -/
theorem no_floor_no_selection (hpos : ∀ o, Persisting o → 0 < price o)
    (hsmall : ∀ ε, 0 < ε → ∃ o, Persisting o ∧ price o < ε) :
    ¬ ∃ o, Selected Persisting price o :=
  no_minimum_of_undercut Persisting price (undercut_of_no_floor Persisting price hpos hsmall)

/-- **With a floor, an option at the floor is selected.** -/
theorem floor_selects (f : ℝ) (hfloor : ∀ o, Persisting o → f ≤ price o) (o : O)
    (ho : Persisting o) (hat : price o = f) : Selected Persisting price o :=
  ⟨ho, fun o' h => hat ▸ hfloor o' h⟩

/-- A selected option reaches a lower floor if every strict surplus can be undercut by
another persisting option. The undercut premise is additional: a discrete price family may
have a minimum strictly above the floor. The price and candidate family are supplied. -/
theorem selected_eq_floor_of_surplus_undercut (f : ℝ)
    (hfloor : ∀ o, Persisting o → f ≤ price o)
    (htrim : ∀ o, Persisting o → f < price o →
      ∃ o', Persisting o' ∧ price o' < price o)
    (o : O) (hs : Selected Persisting price o) : price o = f := by
  apply le_antisymm _ (hfloor o hs.1)
  by_contra h
  obtain ⟨o', ho', hlt⟩ := htrim o hs.1 (lt_of_not_ge h)
  exact (not_le.mpr hlt) (hs.2 o' ho')

/-- **Discrete prices select.** If every price is a whole number of units `u > 0`, some option is
selected as soon as one persists. -/
theorem discrete_selects (u : ℝ) (hu : 0 < u) (n : O → ℕ) (hp : ∀ o, price o = u * n o)
    (hne : ∃ o, Persisting o) : ∃ o, Selected Persisting price o := by
  classical
  have hk : ∃ k, ∃ o, Persisting o ∧ n o = k := by
    obtain ⟨o, ho⟩ := hne
    exact ⟨n o, o, ho, rfl⟩
  obtain ⟨o, ho, hn⟩ := Nat.find_spec hk
  refine ⟨o, ho, fun o' ho' => ?_⟩
  have hmin : Nat.find hk ≤ n o' := Nat.find_min' hk ⟨o', ho', rfl⟩
  rw [hp, hp, hn]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmin) hu.le

end PersistenceMechanics.FloorSelection
