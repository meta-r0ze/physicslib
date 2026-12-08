import PMHadrons.Composite
import PMHadrons.StrangeCarrier

/-!
# The hadron template's switches, read from the composite

The general form (OVERVIEW, "General form"): a hadron's mass is its hold plus terms switched on by
facts about its parts; the parts' masses do not enter. This module reads those facts from the
composite (`Composite`), so they are decided, not declared.

* `lineParts`: the line-tier parts. The strange key's down-family record is tier 1 (FC
  `RowTemplate`, s row: a line), so an `s` or `sbar` constituent is a line part. The meson hold is
  `χ + σ ℓ` cells (`StrangeCarrier.mesonOccupancy`): `pion_cells_from_parts`,
  `kaon_cells_from_parts` read `ℓ` from the composite.
* `Charged`: the composite's electric label is nonzero; the charge-load switch
  (`charged_switches`: `p`, `π⁺`, `K⁺` charged; `n`, `π⁰`, `K⁰` not), exactly the proposed ledgers
  with a charge load.

The closure switch (FC's covering rule) and the hold rule for baryons (the cone) are not read here
yet (TODO, Masses).
-/

noncomputable section
namespace PMHadrons.HadronForm
open PMElementaryParticles Catalogue Composite

/-- A line-tier part: a down-family constituent on the strange key. -/
def isLinePart : Object → Bool
  | .inl (_, g, .inl (_, s)) => decide (g = strange) && decide (s = 1)
  | .inl (_, g, .inr (.inl (_, s))) => decide (g = strange) && decide (s = 1)
  | _ => false

/-- The number of line-tier parts. -/
def lineParts (x : Composite) : ℕ := x.countP isLinePart

/-- The charge-load switch: a nonzero electric label. -/
def Charged (x : Composite) : Prop := x.electric ≠ 0

instance (x : Composite) : Decidable (Charged x) := inferInstanceAs (Decidable (x.electric ≠ 0))

/-- **The pion's hold is `χ` cells, read from its parts** (no line part). -/
theorem pion_cells_from_parts :
    StrangeCarrier.mesonOccupancy (lineParts pionPlus) = 2 ∧
      StrangeCarrier.mesonOccupancy (lineParts pion0) = 2 := by
  decide +kernel

/-- **The kaon's hold is `χ + σ` cells, read from its parts** (one line part, `sbar`). -/
theorem kaon_cells_from_parts :
    StrangeCarrier.mesonOccupancy (lineParts kaonPlus) = 7 ∧
      StrangeCarrier.mesonOccupancy (lineParts kaon0) = 7 := by
  decide +kernel

/-- **The charge-load switch.** -/
theorem charged_switches :
    Charged proton ∧ ¬ Charged neutron ∧ Charged pionPlus ∧ ¬ Charged pion0 ∧
      Charged kaonPlus ∧ ¬ Charged kaon0 := by
  decide +kernel

end PMHadrons.HadronForm
