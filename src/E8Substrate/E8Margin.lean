import E8Substrate.E8Values
import Mathlib.Tactic

/-!
# E8 phase margin

The boundary gap `χ` leaves `Δ−χ` surviving clock phases:

```
phaseMargin = (Δ−χ)/Δ = 41/43.
```
-/

noncomputable section
namespace E8Substrate.E8Margin

def phaseMargin : ℝ :=
  (((E8Substrate.E8Values.Delta - E8Substrate.E8Values.chi : Nat)) : ℝ) /
    (E8Substrate.E8Values.Delta : ℝ)

theorem phaseMargin_eq : phaseMargin = 41 / 43 := by
  unfold phaseMargin
  norm_num [E8Substrate.E8Values.Delta, E8Substrate.E8Values.chi,
    E8Substrate.baseline]

end E8Substrate.E8Margin
