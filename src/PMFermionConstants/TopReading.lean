import PersistenceMechanics.ReadSurvival
import PMSubstrate.ClockScale

/-!
# The top is read on its own, not through colour

A colour record is read only through the colour channel (`ReadoutScale`): colour reads it by
binding lines (PMHadrons `MesonLines`, `NucleonInterface`), and a binding line needs at least one
root update, `ClockScale.recordTick = 1/Delta` electron time units (`colourReadTime`). The shortest
read is the one most favourable to colour, so it is the one used here.

A record that decays at rate `Γ` (electron units) over that read is expected to complete fewer than
one colour reading once `Γ / Delta > log 2` (`PersistenceMechanics.ReadSurvival.unread_of`), and is
then not read by colour. `top_unread`: under `TopWidthBound` (the top's width exceeds
`Delta log 2`, about `29.8` electron masses or `15 MeV`), colour never reads the top. So the top is
read like an isolated persistent record, on shell (`ReadoutScale.persistent_record_read_at_rest`),
and the t row is compared on shell while the other colour rows are compared as ratios.

`TopWidthBound` is the one input. It is a width bound for Decay `TopWidth` (two-body `t -> b W`
with the E8 Fermi constant, the tree W mass and `GaugeModes` polarizations; about `1.5 GeV`,
`Γ / Delta ≈ 68`). Importing it will be a Particles back-edge (`AuditDependencies.backEdges`).
-/

noncomputable section
namespace PMFermionConstants.TopReading
open PersistenceMechanics.ReadSurvival PMSubstrate

/-- The shortest colour read: one root update, in electron time units. -/
abbrev colourReadTime : ℝ := ClockScale.recordTick.electronUnits

theorem colourReadTime_eq : colourReadTime = 1 / (E8Values.Delta : ℝ) := rfl

/-- The top's width (electron units) exceeds `Delta log 2`. To be proved by Decay `TopWidth`. -/
def TopWidthBound (Γ : ℝ) : Prop := (E8Values.Delta : ℝ) * Real.log 2 < Γ

/-- **Colour does not read the top.** -/
theorem top_unread {Γ : ℝ} (h : TopWidthBound Γ) : Unread Γ colourReadTime := by
  apply unread_of
  have hD : (0 : ℝ) < E8Values.Delta := by rw [E8Values.Delta_eq]; norm_num
  unfold TopWidthBound at h
  rw [colourReadTime_eq, mul_one_div, lt_div_iff₀ hD]
  linarith

end PMFermionConstants.TopReading
