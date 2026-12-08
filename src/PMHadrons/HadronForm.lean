import PMHadrons.Composite
import PMHadrons.StrangeCarrier
import PMFermionConstants.MassHop
import PMHadrons.NucleonBase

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

* `Closes`: the closure switch, FC's covering rule read from the parts. A first-generation quark at
  rest covers the time orientations on which it closes every branch (FC
  `MassHop.closing_orientations`: d both, u one) with `+1`; its conjugate runs on the `-E` branch,
  reversing the orientation, with `-1` (`LightPair.conjugate_covers_cancel`); a moving part covers
  nothing. The composite closes its sphere when both orientations are covered with the same sign.
  `proton_closes`, `neutron_closes`; the pions do not close (`pion0_open`: `u ubar` covers the two
  orientations with opposite signs; `pionPlus_open`: `u dbar` leaves one orientation uncovered);
  the kaons do not (`kaonPlus_open`, `kaon0_open`: the moving `sbar` covers both orientations with
  `-1`). So exactly the baryons close, and exactly the baryons hold the cone and carry `-pi D`
  in the proposed ledgers; the mesons hold cells. One proposed term is left over: `K+`'s `+D pi`.

* `template`: hold (closed: the `Δ²` cone; open: `χ + σℓ` cells) plus the covering term (closed:
  `-πD`). Every proposed ledger is the template plus a rest: `proton_template`,
  `neutron_template`, `pionPlus_template`, `pion0_template`, `kaonPlus_template`,
  `kaon0_template`. The rests (`protonRest`, `neutronRest`, the meson residuals) are what is still
  to derive.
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

/-! ## The closure switch -/

/-- A constituent's signed cover of time orientation `t`. A first-generation quark at rest covers
the orientations on which it closes every branch (`MassHop.closingOrientations`) with `+1`; its
conjugate runs on the `-E` branch, reversing the orientation, with `-1`. A moving quark (any other
key) carries the whole covering in its line (FC `LightPair`, `CoveringAtRest`: no row term, but a
cover): both orientations, `+1`, or `-1` for its conjugate. Leptons and bosons cover nothing. -/
def cover (o : Object) (t : Bool) : ℤ :=
  match o with
  | .inl (anti, g, .inl (c, s)) =>
      if g = light then
        if anti then
          (if (!t) ∈ PMFermionConstants.MassHop.closingOrientations 1 (.inl (c, s))
              (.inr (.inl (c, s))) then -1 else 0)
        else
          (if t ∈ PMFermionConstants.MassHop.closingOrientations 1 (.inl (c, s))
              (.inr (.inl (c, s))) then 1 else 0)
      else if anti then -1 else 1
  | _ => 0

/-- The net cover of orientation `t`. -/
def netCover (x : Composite) (t : Bool) : ℤ := (x.map fun o => cover o t).sum

/-- **The closure switch**: both orientations covered, with the same sign. -/
def Closes (x : Composite) : Prop :=
  (0 < netCover x true ∧ 0 < netCover x false) ∨ (netCover x true < 0 ∧ netCover x false < 0)

theorem strange_ne_light : strange ≠ light := by decide

theorem cover_d (c : Fin 3) (t : Bool) : cover (d c) t = 1 := by
  simp [cover, d, quark, (PMFermionConstants.MassHop.closing_orientations c).2.1]

theorem cover_dbar (c : Fin 3) (t : Bool) : cover (dbar c) t = -1 := by
  simp [cover, dbar, quark, (PMFermionConstants.MassHop.closing_orientations c).2.1]

theorem cover_sbar (c : Fin 3) (t : Bool) : cover (sbar c) t = -1 := by
  simp [cover, sbar, quark, strange_ne_light]

/-- u covers one orientation `a`; its conjugate covers the reversed one with `-1`. -/
theorem cover_u (c : Fin 3) : ∃ a : Bool, ∀ t, cover (u c) t = (if t = a then 1 else 0) ∧
    cover (ubar c) t = (if t = !a then -1 else 0) := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (PMFermionConstants.MassHop.closing_orientations c).2.2
  refine ⟨a, fun t => ⟨?_, ?_⟩⟩
  · cases t <;> cases a <;> simp [cover, u, quark, ha]
  · cases t <;> cases a <;> simp [cover, ubar, quark, ha]

theorem proton_closes : Closes proton := by
  obtain ⟨a, ha⟩ := cover_u 0
  obtain ⟨b, hb⟩ := cover_u 1
  have h0 := fun t => (ha t).1
  have h1 := fun t => (hb t).1
  left
  constructor <;>
  (simp only [netCover, proton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1,
      cover_d]
   split_ifs <;> norm_num)

theorem neutron_closes : Closes neutron := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  left
  constructor <;>
  (simp only [netCover, neutron, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
      cover_d]
   split_ifs <;> norm_num)

theorem pion0_open : ¬ Closes pion0 := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  have h0' := fun t => (ha t).2
  simp only [Closes, netCover, pion0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
    h0']
  cases a <;> norm_num

theorem pionPlus_open : ¬ Closes pionPlus := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  simp only [Closes, netCover, pionPlus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, cover_dbar]
  cases a <;> norm_num

theorem kaonPlus_open : ¬ Closes kaonPlus := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  simp only [Closes, netCover, kaonPlus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, cover_sbar]
  cases a <;> norm_num

theorem kaon0_open : ¬ Closes kaon0 := by
  simp only [Closes, netCover, kaon0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    cover_d, cover_sbar]
  norm_num

/-! ## The template: hold plus switched terms -/

instance (x : Composite) : Decidable (Closes x) :=
  inferInstanceAs (Decidable ((0 < netCover x true ∧ 0 < netCover x false) ∨
    (netCover x true < 0 ∧ netCover x false < 0)))

open PMSubstrate.E8Values in
/-- **The hold.** A closed composite holds the one-cycle causal cone, `Δ²` events
(`NucleonBase.causalCone_eq_sq`); an open one holds `χ + σℓ` cells, each a minimal defect
(`MesonMasses.cellBudget`). -/
def hold (x : Composite) : ℝ :=
  if Closes x then (NucleonBase.causalCone : ℝ)
  else (StrangeCarrier.mesonOccupancy (lineParts x) : ℝ) * MesonMasses.cellBudget

open PMSubstrate.E8Values in
/-- **The covering term.** A closed composite saves its sphere's covering, `-πD` (FC `LightPair`). -/
def covering (x : Composite) : ℝ := if Closes x then -(Real.pi * (D : ℝ)) else 0

/-- The template: hold plus the covering term. The charge load and the other residual terms are not
in it yet. -/
def template (x : Composite) : ℝ := hold x + covering x

open PMSubstrate.E8Values in
/-- What the proton's proposed ledger has beyond the template. -/
def protonRest : ℝ := -(1 / (D : ℝ)) + (sigma : ℝ) * CompositeMasses.zTol -
  CompositeMasses.zMar / (chi : ℝ) - PMConstants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ))

open PMSubstrate.E8Values in
/-- What the neutron's proposed ledger has beyond the template. -/
def neutronRest : ℝ := -(1 / (D : ℝ)) + (sigma : ℝ) / 2 +
  ((sigma : ℝ) - (chi : ℝ)) * CompositeMasses.zTol - CompositeMasses.zMar

theorem proton_template : CompositeMasses.proton = template proton + protonRest := by
  simp only [template, hold, covering, proton_closes, ↓reduceIte, NucleonBase.causalCone_eq_sq]
  unfold CompositeMasses.proton CompositeMasses.base protonRest
  push_cast
  ring

theorem neutron_template : CompositeMasses.neutron = template neutron + neutronRest := by
  simp only [template, hold, covering, neutron_closes, ↓reduceIte, NucleonBase.causalCone_eq_sq]
  unfold CompositeMasses.neutron CompositeMasses.base neutronRest
  push_cast
  ring

theorem pionPlus_template :
    MesonMasses.pionPlus = template pionPlus + MesonMasses.pionPlusResidual := by
  rw [MesonMasses.pionPlus_cells]
  simp only [template, hold, covering, pionPlus_open, ↓reduceIte, pion_cells_from_parts.1,
    MesonMasses.pionCells, PMSubstrate.E8Values.chi_eq, Nat.cast_ofNat, add_zero]
  all_goals ring

theorem pion0_template :
    CompositeMasses.pion0 = template pion0 + MesonMasses.pion0Residual := by
  rw [MesonMasses.pion0_cells]
  simp only [template, hold, covering, pion0_open, ↓reduceIte, pion_cells_from_parts.2,
    MesonMasses.pionCells, PMSubstrate.E8Values.chi_eq, Nat.cast_ofNat, add_zero]
  all_goals ring

theorem kaonPlus_template :
    CompositeMasses.kaonPlus = template kaonPlus + MesonMasses.kaonPlusResidual := by
  rw [MesonMasses.kaonPlus_cells]
  simp only [template, hold, covering, kaonPlus_open, ↓reduceIte, kaon_cells_from_parts.1,
    MesonMasses.kaonCells, PMSubstrate.E8Values.chi_eq, PMSubstrate.E8Values.sigma_eq,
    Nat.cast_ofNat, add_zero]
  all_goals ring

theorem kaon0_template :
    CompositeMasses.kaon0 = template kaon0 + MesonMasses.kaon0Residual := by
  rw [MesonMasses.kaon0_cells]
  simp only [template, hold, covering, kaon0_open, ↓reduceIte, kaon_cells_from_parts.2,
    MesonMasses.kaonCells, PMSubstrate.E8Values.chi_eq, PMSubstrate.E8Values.sigma_eq,
    Nat.cast_ofNat, add_zero]
  all_goals ring

end PMHadrons.HadronForm
