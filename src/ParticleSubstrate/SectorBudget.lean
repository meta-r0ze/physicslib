import E8Action.SectorBudget

/-! The aligned clock/capacity instance of E8Action's shared sector budget.
The two-stream dispersion, time-dilation law and generic response accounting
live in E8Action.SectorBudget. This bridge only fixes the existing refresh
length and identifies the existing substrate capacity term. -/
noncomputable section
namespace ParticleSubstrate.SectorBudget
open E8Action PersistenceMechanics

/-- Operational action per tick: operations per refresh times their price and refresh rate.
This is dimensional accounting,
not a derivation of the toll or of equality to the walk's principal phase. -/
theorem refresh_bill (c K : ℝ) :
    OperationalClock.demand c K (1/43) ≤ Real.pi ↔
      c*K ≤ E8Substrate.capacityTerm E8Substrate.baseline := by
  change c*K*(1/43) ≤ Real.pi ↔ c*K ≤ Real.pi*43
  constructor <;> intro h <;> linarith


end ParticleSubstrate.SectorBudget
