import E8Constants.ScalarSector
import E8Constants.ReferenceDirections

/-! **Scalar factor ledger.**

The scalar gain is written as

```
λ = (B − 1/Δ)/(ν+σ+χ),
```

with budget `B = σ−χ = 3`, clock credit `1/Δ`, and `ν+σ+χ = 23` labels.  The
toll is `T = 2λ` and the mass term is `μ² = λ v²`.  `BudgetReadout.budget_readout` gives three for a normalized real repair.
`RegulatoryLabels.restores_iff` gives full coordinate coverage. Reading the
scalar gain from these two accounts is the scalar repair premise.
-/

noncomputable section
namespace E8Constants.ScalarLedger

open E8Constants

/-- Scalar budget `B = σ−χ`. -/
def scalarBudget : ℕ :=
  E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi

theorem scalarBudget_eq : scalarBudget = 3 := by
  norm_num [scalarBudget, E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]

/-- Scalar label count `ν+σ+χ`. -/
def scalarLabels : ℕ :=
  E8Substrate.E8Values.nu + E8Substrate.E8Values.sigma + E8Substrate.E8Values.chi

theorem scalarLabels_eq : scalarLabels = 23 := by
  norm_num [scalarLabels, E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.sigma_eq,
    E8Substrate.E8Values.chi_eq]

/-- Clock credit `1/Δ`. -/
def clockCredit : ℝ := 1 / (E8Substrate.E8Values.Delta : ℝ)

/-- Scalar gain ledger. -/
def scalarGain : ℝ := ((scalarBudget : ℝ) - clockCredit) / (scalarLabels : ℝ)

theorem scalarGain_eq : scalarGain = selfCoupling := by
  unfold scalarGain scalarBudget scalarLabels clockCredit selfCoupling
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq,
    E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.Delta_eq]
  norm_num

/-- Ledger toll `T = 2λ`. -/
theorem twice_scalarGain_eq_stiffnessCost :
    2 * scalarGain = scalarStiffnessCost := by
  rw [scalarGain_eq]
  rfl

/-- Ledger mass term `μ² = λv²`. -/
def scalarMassSq (v : ℝ) : ℝ := scalarGain * v ^ 2

theorem scalarMassSq_eq (v : ℝ) : scalarMassSq v = selfCoupling * v ^ 2 := by
  rw [scalarMassSq, scalarGain_eq]

/-- The budget is the colour-bulk dimension. -/
theorem scalarBudget_eq_colourBulk :
    scalarBudget = E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi := rfl

/-- The budget is the number of real electroweak directions that move the reference. -/
theorem scalarBudget_eq_movedCount :
    scalarBudget = Module.finrank ℝ (ℝ × ℂ) := by
  rw [ReferenceDirections.displacement_dim]
  exact scalarBudget_eq

end E8Constants.ScalarLedger
