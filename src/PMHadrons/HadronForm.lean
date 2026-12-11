import PMHadrons.Composite
import PMHadrons.StrangeCarrier
import PMFermionConstants.MassHop
import PMHadrons.NucleonBase
import PMHadrons.HadronRest
import PMFermionConstants.SupportDimension
import PMKAutomaton.WallRestPhase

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
  both orientations. Identical parts beyond their rest slots move (`restSlots`: colour and
  orientation are not held, spin is; u two, d four), so `uuu` closes (`deltaPlusPlus_closes`).
  The composite closes its sphere when both orientations are covered with the same sign.
  `proton_closes`, `neutron_closes`; the pions do not close (`pion0_open`: `u ubar` covers the two
  orientations with opposite signs; `pionPlus_open`: `u dbar` leaves one orientation uncovered);
  the kaons do not (`kaonPlus_open`, `kaon0_open`: the moving `sbar` covers both orientations with
  `-1`). So exactly the baryons close, and exactly the baryons hold the cone and carry `-pi D`
  in the proposed ledgers; the mesons hold cells. One proposed term is left over: `K+`'s `+D pi`.

* `template`: hold (closed: the `Δ²` cone plus `σℓ/2` cells; open: `χ + σℓ/2` cells) plus the
  covering term (closed: `-πD`). One line-part rule covers both kinds: `lineCost` is `σℓ/2` cells
  (`open_hold_eq`, `closed_hold_eq`). An open composite's other `σℓ/2` cells in the proposed meson
  ledgers are its spin credit step (`kaonSpinStep`; `SpinFlip`), booked once. `lambda0` (`uds`) is the first composite outside the proposed ledgers
  (`lambda0_template_mev`). Every proposed ledger is the template plus a rest: `proton_template`,
  `neutron_template`, `pionPlus_template`, `pion0_template`, `kaonPlus_template`,
  `kaon0_template`. The six canonical rests are `HadronRest` rows (OVERVIEW, "General form");
  `neutron_minus_proton` is the first derived pair.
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

/-- **The kaon's address count is `χ + σ`, read from its parts** (one line part, `sbar`). The
hold is `χ + σ/2` cells (`open_hold_eq`, `lineCost`); the other `σ/2` is the spin credit step. -/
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

/-- The parts' covers of orientation `t`, every first-generation part read at rest. -/
def coverSum (x : Composite) (t : Bool) : ℤ := (x.map fun o => cover o t).sum

/-! ### How many identical parts can be at rest

A first-generation part at rest sits on a closing time step of its record
(`MassHop.closing_orientations`: d has two, u one). Identical parts that sit on the same step
coincide, and a coincident pair persists only if a label the composite holds tells it apart
(PMAction `DistinctionEvents`, `StateIdentity`). In a closed composite colour is not held
(`SingletReference`: a colour axis has no invariant reading, KA `ColourMap`) and the orientation is
not held (`heldReading_forced`). Spin is (`DistinctionEvents`: an opposite-spin pair is told apart
by spin). So a flavor has `2 × (closing steps)` rest slots: u two, d four. Rest is strictly
cheapest (`PersistenceMechanics.BranchPricing.rest_strictly_cheapest`), so every slot is used; a
part beyond the slots moves, and a moving part covers both orientations (`cover`, any other key).

The closure switch does not depend on the spin factor: with one slot per closing step the proton
and neutron still close and Δ⁺⁺ still closes (`deltaPlusPlus_closes`). -/

/-- The rest key of a first-generation quark: conjugation and weak sign. Colour is not held. -/
def restKey : Object → Option (Bool × Fin 2)
  | .inl (anti, g, .inl (_, s)) => if g = light then some (anti, s) else none
  | _ => none

/-- The rest slots of weak sign `s`: two spin states on each closing time step. -/
def restSlots (s : Fin 2) : ℕ :=
  2 * (PMFermionConstants.MassHop.closingOrientations 1 (.inl (0, s)) (.inr (.inl (0, s)))).card

/-- The closing steps do not depend on the colour axis, so colour `0` reads every colour. -/
theorem closingOrientations_colour_free : ∀ (c : Fin 3) (s : Fin 2),
    PMFermionConstants.MassHop.closingOrientations 1 (.inl (c, s)) (.inr (.inl (c, s))) =
      PMFermionConstants.MassHop.closingOrientations 1 (.inl (0, s)) (.inr (.inl (0, s))) := by
  decide +kernel

/-- u has two rest slots, d four. -/
theorem restSlots_eq : restSlots 0 = 2 ∧ restSlots 1 = 4 := by
  decide +kernel

theorem restSlots_ge_two : ∀ s : Fin 2, 2 ≤ restSlots s := by
  decide +kernel

/-- The parts of one rest key beyond its slots: they move. -/
def excess (x : Composite) (anti : Bool) (s : Fin 2) : ℕ :=
  x.countP (fun o => restKey o = some (anti, s)) - restSlots s

/-- What a moving part adds over a part at rest on orientation `t`: the orientation the rest
cover missed, with the part's sign (`-1` for a conjugate, which runs on the reversed orientation). -/
def missed (anti : Bool) (s : Fin 2) (t : Bool) : ℤ :=
  if (if anti then !t else t) ∈
      PMFermionConstants.MassHop.closingOrientations 1 (.inl (0, s)) (.inr (.inl (0, s))) then 0
  else if anti then -1 else 1

/-- The moving parts' extra cover. -/
def excessCover (x : Composite) (t : Bool) : ℤ :=
  ∑ anti : Bool, ∑ s : Fin 2, (excess x anti s : ℤ) * missed anti s t

/-- The net cover of orientation `t`: the parts at rest plus the parts beyond the rest slots. -/
def netCover (x : Composite) (t : Bool) : ℤ := coverSum x t + excessCover x t

/-- No rest key has more than two parts: nothing moves. -/
theorem no_excess {x : Composite}
    (h : ∀ k : Bool × Fin 2, x.countP (fun o => restKey o = some k) ≤ 2) (anti : Bool) (s : Fin 2) :
    excess x anti s = 0 :=
  Nat.sub_eq_zero_of_le ((h (anti, s)).trans (restSlots_ge_two s))

theorem netCover_of_no_excess {x : Composite} (h : ∀ anti s, excess x anti s = 0) (t : Bool) :
    netCover x t = coverSum x t := by
  simp [netCover, excessCover, h]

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

theorem proton_no_excess : ∀ anti s, excess proton anti s = 0 := no_excess (by decide +kernel)
theorem neutron_no_excess : ∀ anti s, excess neutron anti s = 0 := no_excess (by decide +kernel)
theorem pion0_no_excess : ∀ anti s, excess pion0 anti s = 0 := no_excess (by decide +kernel)
theorem pionPlus_no_excess : ∀ anti s, excess pionPlus anti s = 0 := no_excess (by decide +kernel)
theorem kaonPlus_no_excess : ∀ anti s, excess kaonPlus anti s = 0 := no_excess (by decide +kernel)
theorem kaon0_no_excess : ∀ anti s, excess kaon0 anti s = 0 := no_excess (by decide +kernel)
theorem lambda0_no_excess : ∀ anti s, excess lambda0 anti s = 0 := no_excess (by decide +kernel)

theorem proton_closes : Closes proton := by
  obtain ⟨a, ha⟩ := cover_u 0
  obtain ⟨b, hb⟩ := cover_u 1
  have h0 := fun t => (ha t).1
  have h1 := fun t => (hb t).1
  left
  constructor <;>
  (rw [netCover_of_no_excess proton_no_excess]
   simp only [coverSum, proton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1,
      cover_d]
   split_ifs <;> norm_num)

theorem neutron_closes : Closes neutron := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  left
  constructor <;>
  (rw [netCover_of_no_excess neutron_no_excess]
   simp only [coverSum, neutron, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
      cover_d]
   split_ifs <;> norm_num)

theorem pion0_open : ¬ Closes pion0 := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  have h0' := fun t => (ha t).2
  simp only [Closes, netCover_of_no_excess pion0_no_excess]
  simp only [coverSum, pion0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
    h0']
  cases a <;> norm_num

theorem pionPlus_open : ¬ Closes pionPlus := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  simp only [Closes, netCover_of_no_excess pionPlus_no_excess]
  simp only [coverSum, pionPlus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, cover_dbar]
  cases a <;> norm_num

theorem kaonPlus_open : ¬ Closes kaonPlus := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  simp only [Closes, netCover_of_no_excess kaonPlus_no_excess]
  simp only [coverSum, kaonPlus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, cover_sbar]
  cases a <;> norm_num

theorem cover_s (c : Fin 3) (t : Bool) : cover (s c) t = 1 := by
  simp [cover, s, quark, strange_ne_light]

/-- **Λ closes**: `u` covers one orientation, `d` and the moving `s` cover both, all `+1`. -/
theorem lambda0_closes : Closes lambda0 := by
  obtain ⟨a, ha⟩ := cover_u 0
  have h0 := fun t => (ha t).1
  left
  constructor <;>
  (rw [netCover_of_no_excess lambda0_no_excess]
   simp only [coverSum, lambda0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
      cover_d, cover_s]
   split_ifs <;> norm_num)

theorem kaon0_open : ¬ Closes kaon0 := by
  simp only [Closes, netCover_of_no_excess kaon0_no_excess]
  simp only [coverSum, kaon0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    cover_d, cover_sbar]
  norm_num

/-! ## The template: hold plus switched terms -/

instance (x : Composite) : Decidable (Closes x) :=
  inferInstanceAs (Decidable ((0 < netCover x true ∧ 0 < netCover x false) ∨
    (netCover x true < 0 ∧ netCover x false < 0)))

/-- **Δ⁺⁺ closes.** Three u share u's one closing step; two fill its spin slots and the third
moves, covering both orientations: net cover `(1, 3)`. Without the rest slots `uuu` would cover
`(0, 3)` and be booked open, unlike its isospin partner Δ⁻. -/
theorem deltaPlusPlus_closes : Closes deltaPlusPlus := by decide +kernel

theorem deltaPlusPlus_cover : netCover deltaPlusPlus true = 1 ∧ netCover deltaPlusPlus false = 3 := by
  decide +kernel

/-- **Δ⁻ closes**: d covers both orientations at rest or moving. -/
theorem deltaMinus_closes : Closes deltaMinus := by decide +kernel

/-- **The orientation orbit a composite's state is read up to.** A closed composite owns its
sphere, a boundary; a boundary defect is the same state under reversal of its orientation, one
involution with no fixed point, so its states come in orbits of two
(`PersistenceMechanics.StateIdentity.involution_orbit_card`, `Orientation.two_orientations`). An
open composite owns no boundary: orbit one. [Reading: a part's cover is read up to the composite's
state identity.] -/
def orientationOrbit (x : Composite) : ℕ := if Closes x then 2 else 1

/-- **The binding a composite's cover is refreshed under.** A closed composite's net cover closes
(`Closes`): its covering is the owned boundary's stream coupling, one marker per cover (FC
`RowRecord.muon_stream_binding_holds`; the nucleon's covering `−πD` is two such covers). An open
composite's moving part carries no closing cover: no marker. [Reading: a closed cover is a stream
marker, FC's covering rule.] -/
def coverBinding (x : Composite) : PMKAutomaton.WallRestPhase.StreamBinding :=
  if Closes x then ⟨PMKAutomaton.RestWorkload.arcMarkers 43⟩ else ⟨fun _ => false⟩

theorem coverBinding_coherent {x : Composite} (h : Closes x) : (coverBinding x).Coherent := by
  simpa [coverBinding, h] using PMKAutomaton.WallRestPhase.one_marker_binding_coherent

theorem coverBinding_open {x : Composite} (h : ¬ Closes x) : (coverBinding x).marker = fun _ => false := by
  simp [coverBinding, h]

/-- **The held reading of a part's cover orientation** (`Bool`: the two time orientations of its
line; reference `true`). Closed: constant. Open: the orientation itself (the moving part's signed
cover, `netCover`). The closed case is forced, not chosen (`heldReading_forced`). -/
def heldReading (x : Composite) : Bool → Bool := if Closes x then fun _ => true else id

/-- The held reading is re-established every refresh under the composite's binding. -/
theorem heldReading_held (x : Composite) (p : PMKAutomaton.WallRestPhase.Ports) :
    heldReading x ((PMKAutomaton.WallRestPhase.step (coverBinding x).marker)^[43] p).2 =
      heldReading x p.2 := by
  by_cases h : Closes x
  · simp [heldReading, h]
  · rw [coverBinding_open h]
    exact PMKAutomaton.WallRestPhase.no_marker_direction_held _ p

/-- **A closed composite cannot hold the orientation.** Any reading held under its coherent binding
takes one value on both orientations (`WallRestPhase.coherent_held_const`). -/
theorem heldReading_forced {H : Type*} {x : Composite} (h : Closes x) (g : Bool → H)
    (hg : ∀ p : PMKAutomaton.WallRestPhase.Ports,
      g ((PMKAutomaton.WallRestPhase.step (coverBinding x).marker)^[43] p).2 = g p.2) (a b : Bool) :
    g a = g b :=
  PMKAutomaton.WallRestPhase.coherent_held_const (coverBinding x) (coverBinding_coherent h) g hg a b

/-- **The valid returns of a part's cover orientation**: the orientations on which the held
reading agrees with the reference. -/
def coverReturns (x : Composite) : Finset Bool :=
  PersistenceMechanics.StateIdentity.validReturns (heldReading x) Finset.univ true

/-- **The orientation orbit is the number of valid returns.** -/
theorem coverReturns_card (x : Composite) : (coverReturns x).card = orientationOrbit x := by
  unfold coverReturns orientationOrbit heldReading
  split_ifs with h
  · simp [PersistenceMechanics.StateIdentity.validReturns]
  · rw [PersistenceMechanics.StateIdentity.whole_reading_singleton Finset.univ true
      (Finset.mem_univ true)]
    simp

theorem coverReturns_proton : (coverReturns proton).card = 2 := by
  rw [coverReturns_card]; simp [orientationOrbit, proton_closes]

theorem coverReturns_pion0 : (coverReturns pion0).card = 1 := by
  rw [coverReturns_card]; simp [orientationOrbit, pion0_open]

/-- **A closed composite does not hold a part's cover orientation**, derived. Its binding is the
owned boundary's stream coupling (the nucleon's covering `−πD` is two such covers; FC
`RowRecord.muon_stream_binding_holds` for one), and a coherent stream binding reverses every port each
refresh (KA `WallRestPhase.refresh_reverses`). A held reading is re-established every refresh, so it
takes one value on both orientations (`WallRestPhase.coherent_held_const`), and both orientations are
valid returns: two. -/
theorem stream_cover_returns {H : Type*} [DecidableEq H] (b : PMKAutomaton.WallRestPhase.StreamBinding)
    (hb : b.Coherent) (h : Bool → H)
    (hinv : ∀ p : PMKAutomaton.WallRestPhase.Ports,
      h ((PMKAutomaton.WallRestPhase.step b.marker)^[43] p).2 = h p.2) :
    (PersistenceMechanics.StateIdentity.validReturns h Finset.univ true).card = 2 := by
  have hc : ∀ c, h c = h true := fun c =>
    PMKAutomaton.WallRestPhase.coherent_held_const b hb h hinv c true
  have e : PersistenceMechanics.StateIdentity.validReturns h Finset.univ true = Finset.univ := by
    ext c
    simp [PersistenceMechanics.StateIdentity.validReturns, hc c]
  rw [e]
  simp

/-- **The closed count from the binding alone**: two valid returns, through the coherent binding,
not through the choice of held reading. -/
theorem closed_cover_returns {x : Composite} (h : Closes x) : (coverReturns x).card = 2 :=
  stream_cover_returns (coverBinding x) (coverBinding_coherent h) (heldReading x) (heldReading_held x)

/-- **The line-part cost.** A moving (line) part covers both time orientations along its line and
holds the `σ` interaction directions (`StrangeCarrier.lineFootprint_eq`), one cell each, read up to
the two orientations: `σ/2` cells, in every composite. A closed composite does not hold the
orientation (`closed_cover_returns`). Where an open one holds it, that holding is its pair's spin
pattern, priced once by `SpinFlip`: the paper's open `σℓ` (orbit one) counted it a second time. Test
(2026-12-10, `tools/pair_spin_flip.py`): with `σℓ` cells, φ (`s sbar`, `ℓ = 2`) comes out `+7%`;
with `σℓ/2` and the spin price, `−0.14%`. -/
def lineCost (x : Composite) : ℝ :=
  (PMConstants.CarrierDirectionRegister.directions : ℝ) * (lineParts x : ℝ) / 2 *
    PMSubstrate.geometricIndex

theorem lineCost_of_zero {x : Composite} (h : lineParts x = 0) : lineCost x = 0 := by
  simp [lineCost, h]

open PMSubstrate.E8Values in
/-- **The hold.** A closed composite holds the one-cycle causal cone, `Δ²` events
(`NucleonBase.causalCone_eq_sq`), plus its line parts' cost; an open one holds `χ` cells, each a
minimal defect (`PMSubstrate.geometricIndex`), plus its line parts' cost. -/
def hold (x : Composite) : ℝ :=
  if Closes x then (NucleonBase.causalCone : ℝ) + lineCost x
  else (chi : ℝ) * PMSubstrate.geometricIndex + lineCost x

/-- **The open hold**: `χ` cells plus the line cost. -/
theorem open_hold_eq {x : Composite} (h : ¬ Closes x) :
    hold x = (PMSubstrate.E8Values.chi : ℝ) * PMSubstrate.geometricIndex + lineCost x := by
  simp [hold, h]

/-- **The closed hold with line parts**: cone plus `σℓ/2` cells. -/
theorem closed_hold_eq {x : Composite} (h : Closes x) :
    hold x = (NucleonBase.causalCone : ℝ) +
      (PMSubstrate.E8Values.sigma : ℝ) * (lineParts x : ℝ) / 2 * PMSubstrate.geometricIndex := by
  simp only [hold, lineCost, h, ↓reduceIte, PMConstants.CarrierDirectionRegister.directions]

open PMSubstrate.E8Values in
/-- **The covering term.** A closed composite saves its sphere's covering, `-πD` (FC `LightPair`). -/
def covering (x : Composite) : ℝ := if Closes x then -(Real.pi * (D : ℝ)) else 0

/-- The template: hold plus the covering term. The charge load and the other residual terms are not
in it yet. -/
def template (x : Composite) : ℝ := hold x + covering x

/-- Derived view: the proton's canonical rest. -/
abbrev protonRest : ℝ := HadronRest.restProton.value

/-- Derived view: the neutron's canonical rest. -/
abbrev neutronRest : ℝ := HadronRest.restNeutron.value

theorem lineParts_proton : lineParts proton = 0 := by decide +kernel
theorem lineParts_neutron : lineParts neutron = 0 := by decide +kernel
theorem lineParts_lambda0 : lineParts lambda0 = 1 := by decide +kernel

theorem proton_template : CompositeMasses.proton = template proton + protonRest := by
  simp only [template, hold, covering, proton_closes, ↓reduceIte, NucleonBase.causalCone_eq_sq,
    lineCost_of_zero lineParts_proton, add_zero]
  unfold protonRest
  rw [HadronRest.restProton_value]
  unfold CompositeMasses.proton CompositeMasses.base HadronRest.inverseD HadronRest.protonChargeLoad
  push_cast
  ring

theorem neutron_template : CompositeMasses.neutron = template neutron + neutronRest := by
  simp only [template, hold, covering, neutron_closes, ↓reduceIte, NucleonBase.causalCone_eq_sq,
    lineCost_of_zero lineParts_neutron, add_zero]
  unfold neutronRest
  rw [HadronRest.restNeutron_value]
  unfold CompositeMasses.neutron CompositeMasses.base HadronRest.inverseD HadronRest.neutronSymmetry
  push_cast
  ring

theorem neutron_minus_proton :
    CompositeMasses.neutron - CompositeMasses.proton =
        HadronRest.restNeutron.value - HadronRest.restProton.value ∧
      HadronRest.restNeutron.value - HadronRest.restProton.value =
        (PMSubstrate.E8Values.sigma : ℝ) / 2 -
          (PMSubstrate.E8Values.chi : ℝ) * PMSubstrate.tollTerm PMSubstrate.baseline +
          (1 / (PMSubstrate.E8Values.chi : ℝ) - 1) * PMSubstrate.marginTerm PMSubstrate.baseline +
            PMConstants.Values.alpha * ((PMSubstrate.E8Values.D : ℝ) + 1 / (PMSubstrate.E8Values.D : ℝ)) := by
  constructor
  · unfold CompositeMasses.neutron CompositeMasses.proton
    rw [HadronRest.restNeutron_value, HadronRest.restProton_value]
    unfold HadronRest.inverseD HadronRest.neutronSymmetry HadronRest.protonChargeLoad
    ring
  · rw [HadronRest.restNeutron_value, HadronRest.restProton_value]
    unfold HadronRest.inverseD HadronRest.neutronSymmetry HadronRest.protonChargeLoad
    ring

theorem neutron_minus_proton_bounds :
    (2.530988555 : ℝ) < CompositeMasses.neutron - CompositeMasses.proton ∧
      CompositeMasses.neutron - CompositeMasses.proton < 2.530988657 := by
  have hp := CompositeMasses.proton_value
  have hn := CompositeMasses.neutron_value
  constructor <;> nlinarith [hp.1, hp.2, hn.1, hn.2]

theorem neutron_minus_proton_mev_bounds :
    (1.29333249 : ℝ) < (CompositeMasses.neutron - CompositeMasses.proton) * CompositeMasses.me ∧
      (CompositeMasses.neutron - CompositeMasses.proton) * CompositeMasses.me < 1.29333255 := by
  have h := neutron_minus_proton_bounds
  unfold CompositeMasses.me PMSubstrate.SIUnits.electronMassMeV
  constructor <;> nlinarith [h.1, h.2]

theorem lineParts_pionPlus : lineParts pionPlus = 0 := by decide +kernel
theorem lineParts_pion0 : lineParts pion0 = 0 := by decide +kernel
theorem lineParts_kaonPlus : lineParts kaonPlus = 1 := by decide +kernel
theorem lineParts_kaon0 : lineParts kaon0 = 1 := by decide +kernel

theorem pionPlus_template :
    CompositeMasses.pionPlus = template pionPlus + HadronRest.restPionPlus.value := by
  unfold template
  rw [MesonMasses.pionPlus_cells, open_hold_eq pionPlus_open, lineCost_of_zero lineParts_pionPlus]
  simp [covering, pionPlus_open]

theorem pion0_template :
    CompositeMasses.pion0 = template pion0 + HadronRest.restPion0.value := by
  unfold template
  rw [MesonMasses.pion0_cells, open_hold_eq pion0_open, lineCost_of_zero lineParts_pion0]
  simp [covering, pion0_open]

/-- **The kaon's spin credit step**, `σ/2` cells: the half of the proposed ledgers' open line cost
that is not the line part. `SpinFlip.kaon_eq` gives the step from the pion as `(27/4)(1 − r)` lines,
`167.1` MeV against these `175.1` MeV (4.5%); the rest of the kaon ledger stays in
`HadronRest`. -/
def kaonSpinStep : ℝ := (PMSubstrate.E8Values.sigma : ℝ) / 2 * PMSubstrate.geometricIndex

theorem kaonPlus_template :
    CompositeMasses.kaonPlus = template kaonPlus + kaonSpinStep + HadronRest.restKaonPlus.value := by
  unfold template kaonSpinStep
  rw [MesonMasses.kaonPlus_cells, open_hold_eq kaonPlus_open]
  simp only [covering, kaonPlus_open, ↓reduceIte, lineCost, lineParts_kaonPlus,
    PMConstants.CarrierDirectionRegister.directions]
  all_goals (push_cast; ring)

theorem kaon0_template :
    CompositeMasses.kaon0 = template kaon0 + kaonSpinStep + HadronRest.restKaon0.value := by
  unfold template kaonSpinStep
  rw [MesonMasses.kaon0_cells, open_hold_eq kaon0_open]
  simp only [covering, kaon0_open, ↓reduceIte, lineCost, lineParts_kaon0,
    PMConstants.CarrierDirectionRegister.directions]
  all_goals (push_cast; ring)

/-! ## Why a closed composite holds an area and an open one lines

FC's support rule (`SupportDimension`): a held region has at least the dimension of what it
regulates, a boundary needs a closed surface and dimension 2, and Economy holds no more
(`MinimalHeld`, `held_is_support_dimension`); no coordinate has support dimension above 2
(`no_support_dimension_three`). A closed composite owns its sphere, so it regulates a boundary
coordinate and holds dimension 2: a region of time and one space over one cycle, `Δ²` events
(`NucleonBase.causalCone_eq_sq`). An open composite regulates configuration coordinates and no
boundary, so it holds dimension 1: lines, one per cell (`MesonLines.cell_is_minimal_defect`). -/

open PMFermionConstants.SupportDimension in
/-- **A composite that regulates a boundary holds dimension 2.** -/
theorem closed_holds_area {dimension : Invariant → ℕ} {held : ℕ → ℕ}
    {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment : Increment}
    (ht : SupportTyping dimension) (hs : SupportRule dimension held surface increment)
    (hm : MinimalHeld dimension held increment) {n : ℕ}
    (hb : ∃ c ∈ increment n, kind c = .boundary) : held n = 2 := by
  obtain ⟨c, hc, hk⟩ := hb
  exact held_is_support_dimension hs hm ⟨c, hc, by rw [hk]; exact ht.2.2.2⟩
    (fun c _ => no_support_dimension_three ht _)

open PMFermionConstants.SupportDimension in
/-- **A composite that regulates configuration and no boundary holds dimension 1.** -/
theorem open_holds_line {dimension : Invariant → ℕ} {held : ℕ → ℕ}
    {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment : Increment}
    (ht : SupportTyping dimension) (hs : SupportRule dimension held surface increment)
    (hm : MinimalHeld dimension held increment) {n : ℕ}
    (hcfg : ∃ c ∈ increment n, kind c = .configuration)
    (hnb : ∀ c ∈ increment n, kind c ≠ .boundary) : held n = 1 := by
  obtain ⟨c, hc, hk⟩ := hcfg
  obtain ⟨h0, h1, h2, _⟩ := ht
  refine held_is_support_dimension hs hm ⟨c, hc, by rw [hk]; exact h2⟩ ?_
  intro c' hc'
  have hb' := hnb c' hc'
  cases hk' : kind c' with
  | count => simp [h0]
  | channel => simp [h1]
  | configuration => simp [h2]
  | boundary => exact absurd hk' hb'

/-! ## Λ: the first composite outside the proposed ledgers

`lambda0` (`uds`) closes (`lambda0_closes`) and has one line part (`lineParts_lambda0`), so its
template is the closed hold plus `σ/2` cells, less the covering: `Δ² + (σ/2)α⁻¹ − πD`.
This template omits the rest; it is not a complete mass derivation. Lambda's light
pair has the nucleon's spin structure, so the common spin term cancels in Lambda
minus N. That cancellation does not remove the reference, boundary or binding.
`SpinFlip.lambda_template_rest` compares the existing nucleon-referenced account
and retains exactly its mean nucleon rest. Deriving Lambda's own rest remains open. -/

theorem lambda0_template :
    template lambda0 = (PMSubstrate.E8Values.Delta : ℝ) ^ 2 +
      (PMSubstrate.E8Values.sigma : ℝ) / 2 * PMSubstrate.geometricIndex -
        Real.pi * (PMSubstrate.E8Values.D : ℝ) := by
  unfold template
  rw [closed_hold_eq lambda0_closes, lineParts_lambda0, NucleonBase.causalCone_eq_sq]
  simp only [covering, lambda0_closes, ↓reduceIte]
  push_cast
  ring

/-- **Lambda template in MeV**: the certified hold plus covering, with no rest. -/
theorem lambda0_template_mev :
    (1113.47878 : ℝ) < template lambda0 * CompositeMasses.me ∧
      template lambda0 * CompositeMasses.me < 1113.47879 := by
  rw [lambda0_template]
  have hg := CompositeMasses.g_b; have hp := CompositeMasses.pi_b
  unfold CompositeMasses.me PMSubstrate.SIUnits.electronMassMeV
  rw [PMSubstrate.E8Values.sigma_eq, PMSubstrate.E8Values.D_eq, PMSubstrate.E8Values.Delta_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2]

end PMHadrons.HadronForm
