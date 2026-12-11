import PMAction.Execution.ModeRecord
import PMSubstrate.CapacityBarbier

/-!
# Defect prices read from execution records

PM-1 System 2 prices a minimal defect with six terms, each an expected number of
transitions per cycle (`PersistenceMechanics.EventCount.expected_count_linear`). PMSubstrate
derives each term from E8 (`Impedance`, `CapacityBarbier`, `Descartes`, `TollFilters`,
`PersistenceEvents`, `PersistenceMaximin`). This module asks the other direction: does an
execution record, with the forced record tick `κ = 1/Δ`, book the same price?

| Term | Status here |
|---|---|
| Capacity `πΔ` | Agrees two ways (`capacity_two_ways`). |
| Map `χ`, Margin, Governor | Same objects on both sides (shared definitions). |
| Toll | Two factors of one price `c₀ f`. System 2's Toll is the frequency `f` of transitions that keep the defect. The record's Toll is a positive floor per transition (a duration); reading it as `c₀` is a reading, not a theorem (`toll_price_pos_iff` needs only positivity). |
| Protocol | Same split. The record's Protocol is the coherent exchange that must be present; System 2's Protocol is the frequency `1/167` of the one coordinated successor, removed. |

## Capacity two ways

* Geometric (System 2): a support of causal width `Δ` has integrated extent at most
  `capacityTerm baseline = πΔ`, attained (`Capacity.capacity_is_max`, Barbier).
* Execution: one record line turns phase `E·κ ≤ π` per record tick
  (`ModeRecord.single_line_iff`). Over one cycle it books `massEvents (E·κ) = E` events
  (`lineEvents_eq`). The largest booking is `πΔ` (`line_capacity`).

Both are the same number for the same reason: phase per tick is bounded by `π`, and a
cycle has `Δ` ticks.

## Toll and Protocol: price and frequency

PM prices a pillar as toll times frequency, `Z = c₀ f`
(`PersistenceMechanics.EventCount.expected_count_linear`). The necessity layer
(`PersistenceMechanics.PillarNecessity`) states each pillar as a sign or a presence: Toll is
`0 < tollFloor`, Protocol is `Present`. It does not count transitions. System 2 counts them: its
six terms are the frequencies `f`. So the two layers give the two factors.

* Toll. System 2's `tollTerm` is the frequency of transitions that keep the defect
  (`PersistenceEvents.toll_persistence`). The record's Toll is `0 < tollFloor`, a minimum duration
  per transition. Both are per-transition and positive; reading the floor as the price `c₀` (one by
  Closure, `TollAmplitude.unflagged_scale`) is a reading. PersistenceMechanics OVERVIEW warns that a
  Toll price is not the duration floor of the necessity model, so this stays a reading.
  `toll_price_pos_iff` uses only positivity: with `c₀` positive exactly when the record has its
  Toll pillar, the price `c₀ · tollTerm` is positive exactly then.
* The flag booking (`ModeRecord.recordBooking_eq`: `c₀ · T · flag`) has the same form with a
  different frequency: registrations of the record's phase readout. It is not the Toll term. For
  the electron, one cycle books `Δ sin²(1/(2Δ)) ≈ 1/(4Δ) ≈ 5.8e-3`, about 490 times `tollTerm`.
* Protocol. The record's Protocol is present (coherent exchange between the walls,
  `UnitaryProtocol`). Its update is a function, so a state has one successor. System 2 prices how
  often that successor is the coordinated one among the residual addresses: `1/167`, removed
  (`PersistenceEvents.protocol_persistence`).

Both frequencies come from a record (KA `VertexTicks`). The label spaces sit on the refresh: the
legs are active-tick services (each booked once per refresh, so uniform for every labelling), the
target an axis × tick cell. The keeping filter comes from the record's update: its refresh reverses
every port, so it holds everything except the global orientation, and its valid returns
(`StateIdentity.validReturns`) are a reference and its reversal (`valid_returns_eq`);
`toll_from_update` recovers `tollTerm`. Protocol: one successor among the `167` residual cells,
`record_protocol`. The three legs: the record's legs are one bit, so `Arity` gives three
(`record_three_legs`).
-/

noncomputable section
namespace PMAction.Execution.DefectPrice
open PMSubstrate PMSubstrate.E8Values

/-- Events booked over one cycle by a record line with rest energy `E` at the record tick. -/
def lineEvents (E : ℝ) : ℝ :=
  OccupancyCost.massEvents (E * ClockScale.recordTick.electronUnits)

/-- At the record tick a line books its own rest energy as events. -/
theorem lineEvents_eq (E : ℝ) : lineEvents E = E := by
  have hD : (Delta : ℝ) ≠ 0 := by rw [Delta_eq]; norm_num
  unfold lineEvents
  rw [OccupancyCost.massEvents_eq]
  show (Delta : ℝ) * (E * (1 / (Delta : ℝ))) = E
  field_simp

theorem capacity_baseline : capacityTerm baseline = Real.pi * (Delta : ℝ) := by
  rw [Delta_eq]; rfl

/-- **One line books at most `πΔ` events per cycle**, and attains it. -/
theorem line_capacity :
    IsGreatest {m : ℝ | ∃ E, 0 ≤ E ∧
        E * ClockScale.recordTick.electronUnits ≤ Real.pi ∧ m = lineEvents E}
      (capacityTerm baseline) := by
  rw [capacity_baseline]
  constructor
  · refine ⟨Real.pi * (Delta : ℝ), by positivity,
      ModeRecord.single_line_iff.2 le_rfl, (lineEvents_eq _).symm⟩
  · rintro m ⟨E, _, h, rfl⟩
    rw [lineEvents_eq]
    exact ModeRecord.single_line_iff.1 h

/-- **Capacity agrees two ways.** The System-2 Capacity term is both the Barbier maximum of a
width-`Δ` support and the largest one-line booking of an execution record per cycle. -/
theorem capacity_two_ways :
    ((∀ h : ℝ → ℝ, Continuous h → (∀ θ, h θ + h (θ + Real.pi) ≤ PMSubstrate.E8Values.Delta) →
        ∫ θ in (0)..(2 * Real.pi), h θ ≤ capacityTerm baseline) ∧
      ∃ h : ℝ → ℝ, Continuous h ∧ (∀ θ, h θ + h (θ + Real.pi) ≤ PMSubstrate.E8Values.Delta) ∧
        ∫ θ in (0)..(2 * Real.pi), h θ = capacityTerm baseline) ∧
    IsGreatest {m : ℝ | ∃ E, 0 ≤ E ∧
        E * ClockScale.recordTick.electronUnits ≤ Real.pi ∧ m = lineEvents E}
      (capacityTerm baseline) :=
  ⟨Capacity.capacity_is_max baseline, line_capacity⟩

theorem tollTerm_pos : 0 < tollTerm baseline := by
  norm_num [tollTerm, baseline, Parameters.nodeCapacity, Parameters.resolution]

/-- **Toll: the price is positive exactly when the record has its Toll pillar.** The price of the
System-2 Toll term is `c₀ · f_TOL` with `c₀` the record's floor. -/
theorem toll_price_pos_iff {E P : Type*} [NormedAddCommGroup E]
    (m : PersistenceMechanics.PillarNecessity.Model E P) :
    0 < m.tollFloor * tollTerm baseline ↔ PersistenceMechanics.PillarNecessity.Toll m := by
  unfold PersistenceMechanics.PillarNecessity.Toll
  constructor
  · intro h; exact (pos_iff_pos_of_mul_pos h).2 tollTerm_pos
  · intro h; exact mul_pos h tollTerm_pos

end PMAction.Execution.DefectPrice
