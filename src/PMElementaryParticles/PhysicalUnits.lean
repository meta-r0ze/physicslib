import PMSubstrate.ClockScale
import PMElementaryParticles.SharedUnits
import Mathlib.Tactic

/-! **Comparison / unit conversion.**

Natural-unit lifetimes are in `m_e⁻¹`.  This module converts them to seconds
using the measured electron mass and `ħc`.  These are comparison inputs, not
E8-derived numbers.
-/

noncomputable section
namespace PMElementaryParticles.PhysicalUnits

open PMElementaryParticles.SharedUnits

/-- Electron time unit `ħ/(m_e c²)` in seconds. -/
def electronTime : ℝ := hbarc / (me * PMSubstrate.SIUnits.cFmPerSecond)

theorem electronTime_pos : 0 < electronTime := by
  unfold electronTime PMSubstrate.SIUnits.cFmPerSecond hbarc PMSubstrate.SIUnits.hbarcMeVFm me PMSubstrate.SIUnits.electronMassMeV
  norm_num

/-- Broad certified enclosure of the electron time unit. -/
theorem electronTime_bounds :
    (1.2880e-21 : ℝ) < electronTime ∧ electronTime < 1.2882e-21 := by
  unfold electronTime PMSubstrate.SIUnits.cFmPerSecond hbarc PMSubstrate.SIUnits.hbarcMeVFm me PMSubstrate.SIUnits.electronMassMeV
  constructor <;> norm_num

/-- The electron time unit to `10⁻⁸`: `1.28808866–1.28808867 × 10⁻²¹` s. -/
theorem electronTime_tight :
    (1.28808866e-21 : ℝ) < electronTime ∧ electronTime < 1.28808867e-21 := by
  unfold electronTime PMSubstrate.SIUnits.cFmPerSecond hbarc PMSubstrate.SIUnits.hbarcMeVFm me PMSubstrate.SIUnits.electronMassMeV
  constructor <;> norm_num

/-- Physical root-update duration for the single shared supplied clock calibration. -/
def rootTickSeconds (clock : PMSubstrate.ClockScale.TickDuration) : ℝ :=
  PMSubstrate.ClockScale.seconds clock electronTime

/-- Physical duration of Delta root updates; the clock calibration remains supplied. -/
def rootPeriodSeconds (clock : PMSubstrate.ClockScale.TickDuration) : ℝ :=
  PMSubstrate.ClockScale.periodTime clock * electronTime

end PMElementaryParticles.PhysicalUnits
