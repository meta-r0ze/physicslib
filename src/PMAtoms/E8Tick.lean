import PMSubstrate.ClockScale
import Mathlib.Tactic

/-! **Experimental/candidate module.** Not part of `certifiedMass`.

# E8 tick

Delta = 43 counts root updates. Their duration is derived: one root update lasts `1/Delta`
electron time units (`PMSubstrate.ClockScale.recordTick`, forced by `mass_reading_iff`), so one
period of Delta updates (`e8Tick`) lasts one electron time unit (`recordTick_period`). The retired
unit tick (one update per electron time unit, period 43) failed that reading; it is in git
history. Counts of updates per period (alpha flux, nested gates) use `ClockHierarchy.periodUpdates`
(`Delta`), not this duration. The generic APIs below take any `TickDuration`.
-/

noncomputable section
namespace PMAtoms

/-- One clock period (Delta root updates) in electron time units (`m_e⁻¹`), at the derived tick. -/
def e8Tick : ℝ := PMSubstrate.ClockScale.periodTime PMSubstrate.ClockScale.recordTick

theorem e8Tick_eq : e8Tick = 1 := PMSubstrate.ClockScale.recordTick_period

/-- Number of clock periods (each Delta root updates) in a lifetime given in electron time units. -/
def lifetimeTicks (tau : ℝ) : ℝ := tau / e8Tick

theorem lifetimeTicks_eq (tau : ℝ) : lifetimeTicks tau = tau / e8Tick := rfl

/-- Generic calibration: electron-time duration of one full clock period. -/
def physicalE8Period (clock : PMSubstrate.ClockScale.TickDuration) : ℝ :=
  PMSubstrate.ClockScale.periodTime clock

def lifetimeRootUpdates (clock : PMSubstrate.ClockScale.TickDuration) (tau : ℝ) : ℝ :=
  tau / clock.electronUnits

def lifetimePeriods (clock : PMSubstrate.ClockScale.TickDuration) (tau : ℝ) : ℝ :=
  tau / physicalE8Period clock

theorem record_lifetimePeriods (tau : ℝ) :
    lifetimePeriods PMSubstrate.ClockScale.recordTick tau = lifetimeTicks tau := rfl

end PMAtoms
