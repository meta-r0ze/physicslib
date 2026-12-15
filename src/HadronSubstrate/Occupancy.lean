import E8Substrate.OccupancyCost
import HadronSubstrate.Composite
import ParticleAction.SharedUnits
import E8Substrate.E8Values
import E8Constants.Values
import E8Substrate.PillarValues
import Mathlib.Analysis.Real.Pi.Bounds
import PersistenceMechanics.SelectionSymmetry
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import HadronSubstrate.ChannelShares
import HadronSubstrate.Units

/-!
# Composite occupancy: the minimum room a persistent configuration holds

On E8 a composite is a cohort of elementary carriers placed on substrate cells. Its mass is the
**occupancy cost** `n · α⁻¹ + residual`, where `n` is the number of cells the persistent
configuration holds. This module makes the "minimum room" reading precise, all E8-native.

* `minOccupancy_le` / `not_persistent_of_card_lt` — the **minimum-room principle**: every
  persistent placement holds at least `n` cells, and a placement below `n` has nowhere to stand
  and is not persistent (it rearranges).
* `two_le_length_of_colourNeutral` / `occupancy_ge_two_of_colourNeutral` — a colour-neutral
  composite needs at least two carriers, so under one cell per carrier it needs at least
  `χ = 2` cells. This derives the pion's occupancy **lower bound**; the kaon's extra `σ` is the
  remaining input (`StrangeCarrier`).
* `tied_minimal_of_moved` — a relabeling that preserves persistence and occupancy and moves a
  least-occupancy placement produces a *second* one, so occupancy alone does not select a
  placement. The minimum occupancy number may still be fixed even when its placements tie.

Standard-Model objects do not appear here.
-/

namespace HadronSubstrate.Occupancy

open Finset E8Substrate.OccupancyCost

/-- A placement of a carrier cohort: the finite set of substrate cells it holds. -/
abbrev Placement (Cell : Type*) := Finset Cell

/-- Occupancy: the number of cells held. -/
def occupancy (p : Placement Cell) : ℕ := p.card

variable {Cell : Type*} [Fintype Cell] [DecidableEq Cell]

/-- The occupancies of the persistent placements. -/
noncomputable def persistentOccupancies (P : Placement Cell → Prop) : Finset ℕ := by
  classical
  exact (univ.filter P).image occupancy

/-- **Minimum room.** The least occupancy among persistent placements. -/
noncomputable def minOccupancy (P : Placement Cell → Prop) (h : ∃ p, P p) : ℕ := by
  classical
  exact (persistentOccupancies P).min' (by
    obtain ⟨p, hp⟩ := h
    exact ⟨occupancy p, mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩⟩)

omit [DecidableEq Cell] in
/-- **Minimum-room principle.** Every persistent placement holds at least the minimum occupancy. -/
theorem minOccupancy_le {P : Placement Cell → Prop} (h : ∃ p, P p) {p : Placement Cell}
    (hp : P p) : minOccupancy P h ≤ occupancy p := by
  classical
  exact min'_le _ _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩)

omit [DecidableEq Cell] in
/-- **Below the minimum room nothing persists.** A placement holding fewer than `n` cells cannot
be self-supporting, so it rearranges. -/
theorem not_persistent_of_card_lt {P : Placement Cell → Prop} (h : ∃ p, P p)
    {p : Placement Cell} (hlt : occupancy p < minOccupancy P h) : ¬ P p :=
  fun hp => absurd (lt_of_lt_of_le hlt (minOccupancy_le h hp)) (Nat.lt_irrefl _)

/-! ## Colour neutrality forces at least two carriers

A coloured carrier has unequal colour counts on some two axes (`IsColoured`: a quark or an
antiquark). A colour-neutral composite (`Composite.ColourNeutral`: equal counts on every axis, so
`rgb` and `c cbar` both qualify) of coloured carriers cannot have one carrier, so a nonempty one has
at least two. Under one cell per carrier, that is an occupancy lower bound of `χ = 2`. -/

/-- A coloured carrier: its colour counts differ on some two axes. -/
def IsColoured (o : ParticleAction.Catalogue.Object) : Prop :=
  ∃ k k' : Fin 3, Composite.colourOn k o ≠ Composite.colourOn k' o

/-- **A colour-neutral nonempty composite of coloured carriers has at least two.** -/
theorem two_le_length_of_colourNeutral {x : Composite} (h : Composite.ColourNeutral x)
    (hq : ∀ o ∈ x, IsColoured o) (hne : x ≠ []) : 2 ≤ x.length := by
  rcases x with _ | ⟨o, _ | ⟨o', rest⟩⟩
  · exact absurd rfl hne
  · obtain ⟨k, k', hkk⟩ := hq o (List.mem_singleton_self o)
    have he : Composite.colourOn k o = Composite.colourOn k' o := by
      simpa [Composite.colourCount] using h k k'
    exact absurd he hkk
  · simp

omit [Fintype Cell] [DecidableEq Cell] in
/-- **Occupancy lower bound `χ`.** A colour-neutral nonempty composite of coloured carriers, placed
with one cell per carrier, holds at least `χ = 2` cells. -/
theorem occupancy_ge_two_of_colourNeutral {x : Composite} (h : Composite.ColourNeutral x)
    (hq : ∀ o ∈ x, IsColoured o) (hne : x ≠ []) (p : Placement Cell) (hp : x.length ≤ occupancy p) :
    2 ≤ occupancy p :=
  le_trans (two_le_length_of_colourNeutral h hq hne) hp

/-! ## Derived or tied -/

omit [Fintype Cell] [DecidableEq Cell] in
/-- A relabeling that preserves the persistence predicate and the occupancy, applied to a
least-occupancy persistent placement, yields a *second* one. So the occupancy `n` has multiple
minimizers and no occupancy-only cost singles out a placement. This does not prevent deriving
the minimum occupancy number: different placements can all have the same known minimum. -/
theorem tied_minimal_of_moved {P : Placement Cell → Prop} {σ : Placement Cell ≃ Placement Cell}
    (hP : ∀ p, P (σ p) ↔ P p) (hcard : ∀ p, occupancy (σ p) = occupancy p)
    {p : Placement Cell} (hp : P p) (hmove : σ p ≠ p) :
    σ p ≠ p ∧ P (σ p) ∧ occupancy (σ p) = occupancy p :=
  ⟨hmove, (hP p).mpr hp, hcard p⟩

end HadronSubstrate.Occupancy
