import PMSubstrate.E8Values
import PMSubstrate.OccupancyCost
import Mathlib.Tactic

/-!
# Root updates and physical time

Delta counts root updates. A root update has a duration kappa in electron time units
(`TickDuration`). Kappa is forced: the canonical conversion `OccupancyCost.massEvents` reads a
record's mass (electron units) from its phase per tick, and a record of energy `E` advances `E kappa`
per tick (PMAction `ModeRecord.modeUpdate_mode`). The reading returns `E` exactly when
`kappa = 1/Delta` (`mass_reading_iff`), so the tick is `recordTick`, and one period of Delta updates
lasts one electron time unit (`recordTick_period`). One reversal per Delta updates is then the unit
electron rate (`recordTick_electron_rate`).

The legacy unit-tick candidate `legacyUnitTick` (kappa = 1, period 43) fails the reading: it gives
the electron rate `1/Delta`, and unit rate at kappa = 1 needs Delta reversals per Delta updates,
against the strict Margin ceiling (`legacy_unit_rate_excludes_margin`). It stays only for PMAtoms
`E8Tick` until that is moved to `recordTick` (PMAtoms TODO).
-/
noncomputable section
namespace PMSubstrate.ClockScale

/-- Duration of one root update in electron time units; the physical value is `recordTick`. -/
structure TickDuration where
  electronUnits : ℝ
  positive : 0 < electronUnits

def periodTime (clock : TickDuration) : ℝ := (E8Values.Delta : ℝ)*clock.electronUnits

/-- Legacy comparison convention (kappa = 1); excluded by `mass_reading_iff`. -/
def legacyUnitTick : TickDuration := ⟨1,by norm_num⟩

def seconds (clock : TickDuration) (electronSecond : ℝ) : ℝ := clock.electronUnits*electronSecond

/-- Unit conversion for an observed reversal count. No physical mass is defined here. -/
def perElectronTime (clock : TickDuration) (reversals ticks : ℝ) : ℝ :=
  reversals / (ticks*clock.electronUnits)

theorem legacy_period : periodTime legacyUnitTick = 43 := by
  norm_num [periodTime,legacyUnitTick,E8Values.Delta,E8Values.Delta_eq]

theorem one_per_period_legacy : perElectronTime legacyUnitTick 1 E8Values.Delta = 1/43 := by
  norm_num [perElectronTime,legacyUnitTick,E8Values.Delta,E8Values.Delta_eq]

/-- Conditional on the context rate relation and electron rate 1; not a calibration proof. -/
theorem one_per_period_unit_rate (clock : TickDuration)
    (h : perElectronTime clock 1 E8Values.Delta = 1) : clock.electronUnits = 1/43 := by
  have hp := clock.positive
  change (1 : ℝ)/(43*clock.electronUnits) = 1 at h
  have hd : (43 : ℝ)*clock.electronUnits ≠ 0 := by positivity
  have he := (div_eq_iff hd).mp h
  linarith

theorem legacy_unit_rate_saturates (r : ℝ)
    (h : perElectronTime legacyUnitTick r E8Values.Delta = 1) : r = 43 := by
  norm_num [perElectronTime,legacyUnitTick,E8Values.Delta,E8Values.Delta_eq] at h
  linarith

theorem legacy_unit_rate_excludes_margin (r : ℝ) (hm : r ≤ 42) :
    perElectronTime legacyUnitTick r E8Values.Delta ≠ 1 := by
  intro h
  have := legacy_unit_rate_saturates r h
  linarith

/-- **The tick is forced.** The canonical conversion reads the per-tick phase `E κ` of a record of
energy `E ≠ 0` as `E` exactly when `κ = 1/Delta`. -/
theorem mass_reading_iff {E κ : ℝ} (hE : E ≠ 0) :
    OccupancyCost.massEvents (E * κ) = E ↔ κ = 1 / (E8Values.Delta : ℝ) := by
  have hD : (E8Values.Delta : ℝ) ≠ 0 := by rw [E8Values.Delta_eq]; norm_num
  rw [OccupancyCost.massEvents_eq]
  constructor
  · intro h
    have h2 : E * (κ * (E8Values.Delta : ℝ) - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hE
    · rw [eq_div_iff hD]; linarith
  · intro h
    rw [h, mul_comm E, ← mul_assoc, mul_one_div_cancel hD, one_mul]

/-- The physical tick: one root update lasts `1/Delta` electron time units (`mass_reading_iff`). -/
def recordTick : TickDuration := ⟨1 / (E8Values.Delta : ℝ), by rw [E8Values.Delta_eq]; norm_num⟩

theorem recordTick_period : periodTime recordTick = 1 := by
  norm_num [periodTime, recordTick, E8Values.Delta, E8Values.Delta_eq]

theorem recordTick_electron_rate : perElectronTime recordTick 1 E8Values.Delta = 1 := by
  norm_num [perElectronTime, recordTick, E8Values.Delta, E8Values.Delta_eq]

theorem legacy_fails_reading : OccupancyCost.massEvents (1 * legacyUnitTick.electronUnits) ≠ 1 := by
  intro h
  have := (mass_reading_iff (E := 1) one_ne_zero).mp h
  norm_num [legacyUnitTick, E8Values.Delta, E8Values.Delta_eq] at this

end PMSubstrate.ClockScale
