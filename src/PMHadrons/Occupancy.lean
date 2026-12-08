import PMHadrons.MesonMasses
import PMHadrons.Composite
import PersistenceMechanics.SelectionSymmetry
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Composite occupancy: the minimum room a persistent configuration holds

On E8 a composite is a cohort of elementary carriers placed on substrate cells. Its mass is the
**occupancy cost** `n · α⁻¹ + residual`, where `n` is the number of cells the persistent
configuration holds. This module makes the "minimum room" reading precise, all E8-native.

* `minOccupancy_le` / `not_persistent_of_card_lt` — the **minimum-room principle**: every
  persistent placement holds at least `n` cells, and a placement below `n` has nowhere to stand
  and is not persistent (it rearranges).
* `occupancyMass`, `pionPlus_eq_occupancyMass`, `kaonPlus_eq_occupancyMass` — the meson ledgers
  *are* the occupancy form `n · cellBudget + residual`.
* `two_le_length_of_colourNeutral` / `occupancy_ge_two_of_colourNeutral` — a colour-neutral
  composite needs at least two carriers, so under one cell per carrier it needs at least
  `χ = 2` cells. This derives the pion's occupancy **lower bound**; the kaon's extra `σ` is the
  remaining input (`StrangeCarrier`).
* `tied_minimal_of_moved` — a relabeling that preserves persistence and occupancy and moves a
  least-occupancy placement produces a *second* one, so occupancy alone does not select a
  placement and `n` stays an input until the persistence predicate forces a unique minimizer.

Standard-Model objects do not appear here.
-/

namespace PMHadrons.Occupancy

open Finset PMSubstrate.OccupancyCost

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

/-! ## The meson ledgers are the occupancy form -/

/-- The E8 mass of a composite of occupancy `n`: `n` six-pillar cell budgets plus the residual. -/
noncomputable abbrev occupancyMass (n : ℕ) (residual : ℝ) : ℝ :=
  cost (cells n residual)

theorem occupancyMass_eq_cost (n : ℕ) (residual : ℝ) :
    occupancyMass n residual = cost (cells n residual) := rfl

/-- The pion ledger is the occupancy form with `n = χ = 2`. -/
theorem pionPlus_eq_occupancyMass :
    PMHadrons.MesonMasses.pionPlus = occupancyMass 2 PMHadrons.MesonMasses.pionPlusResidual := by
  rw [PMHadrons.MesonMasses.pionPlus_cells]
  rw [occupancyMass_eq_cost, cost_cells, ← PMHadrons.MesonMasses.cellBudget]
  unfold PMHadrons.MesonMasses.pionCells
  rw [PMSubstrate.E8Values.chi_eq]

/-- The kaon ledger is the occupancy form with `n = σ + χ = 7`. -/
theorem kaonPlus_eq_occupancyMass :
    PMHadrons.CompositeMasses.kaonPlus =
      occupancyMass 7 PMHadrons.MesonMasses.kaonPlusResidual := by
  rw [PMHadrons.MesonMasses.kaonPlus_cells]
  rw [occupancyMass_eq_cost, cost_cells, ← PMHadrons.MesonMasses.cellBudget]
  unfold PMHadrons.MesonMasses.kaonCells
  rw [PMSubstrate.E8Values.sigma_eq, PMSubstrate.E8Values.chi_eq]
  norm_num

/-- The neutral pion ledger is the occupancy form with `n = χ = 2`. -/
theorem pion0_eq_occupancyMass :
    PMHadrons.CompositeMasses.pion0 = occupancyMass 2 PMHadrons.MesonMasses.pion0Residual := by
  rw [PMHadrons.MesonMasses.pion0_cells]
  rw [occupancyMass_eq_cost, cost_cells, ← PMHadrons.MesonMasses.cellBudget]
  unfold PMHadrons.MesonMasses.pionCells
  rw [PMSubstrate.E8Values.chi_eq]

/-- The neutral kaon ledger is the occupancy form with `n = σ + χ = 7`. -/
theorem kaon0_eq_occupancyMass :
    PMHadrons.CompositeMasses.kaon0 = occupancyMass 7 PMHadrons.MesonMasses.kaon0Residual := by
  rw [PMHadrons.MesonMasses.kaon0_cells]
  rw [occupancyMass_eq_cost, cost_cells, ← PMHadrons.MesonMasses.cellBudget]
  unfold PMHadrons.MesonMasses.kaonCells
  rw [PMSubstrate.E8Values.sigma_eq, PMSubstrate.E8Values.chi_eq]
  norm_num

/-! ## Colour neutrality forces at least two carriers

A coloured carrier has unequal colour counts on some two axes (`IsColoured`: a quark or an
antiquark). A colour-neutral composite (`Composite.ColourNeutral`: equal counts on every axis, so
`rgb` and `c cbar` both qualify) of coloured carriers cannot have one carrier, so a nonempty one has
at least two. Under one cell per carrier, that is an occupancy lower bound of `χ = 2`. -/

/-- A coloured carrier: its colour counts differ on some two axes. -/
def IsColoured (o : PMElementaryParticles.Catalogue.Object) : Prop :=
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
minimizers and no occupancy-only cost singles out a placement: `n` is derivable only when the
persistence predicate forces a **unique** minimizer (`SelectionSymmetry.unique_minimizer_fixed`),
and otherwise stays an input. -/
theorem tied_minimal_of_moved {P : Placement Cell → Prop} {σ : Placement Cell ≃ Placement Cell}
    (hP : ∀ p, P (σ p) ↔ P p) (hcard : ∀ p, occupancy (σ p) = occupancy p)
    {p : Placement Cell} (hp : P p) (hmove : σ p ≠ p) :
    σ p ≠ p ∧ P (σ p) ∧ occupancy (σ p) = occupancy p :=
  ⟨hmove, (hP p).mpr hp, hcard p⟩

end PMHadrons.Occupancy
