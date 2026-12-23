import E8Constants.InterfaceWeightWindow
import E8Substrate.DerivedParameters
import E8Substrate.PersistenceMaximin

/-! **Geometric interface modes from E8Substrate.**

The five-mode count is already owned by `E8Substrate.Derived.configDim`:

```
configDim D q = (D − q) + 2 = 3 spatial + 2 boundary = σ.
```

The maximin result is conditional on testing this mode family.
-/

noncomputable section
namespace E8Constants.InterfaceGeometry

open E8Constants

/-- The substrate's configuration dimension at `D=4`, one time direction. -/
abbrev activeResponseModes : ℕ :=
  E8Substrate.Derived.configDim E8Substrate.E8Values.D 1

theorem activeResponseModes_eq : activeResponseModes = 5 := by
  unfold activeResponseModes E8Substrate.Derived.configDim
  rw [E8Substrate.E8Values.D_eq]

/-- The configuration dimension is the interaction rank `σ`. -/
theorem activeResponseModes_eq_sigma :
    activeResponseModes = E8Substrate.E8Values.sigma := by
  rw [activeResponseModes_eq, E8Substrate.E8Values.sigma_eq]

/-- The maximin persistence law is uniform on five modes. -/
theorem uniform_five_weights (p : Fin 5 → ℝ)
    (hp : E8Substrate.PersistenceMaximin.Maximin p) (i : Fin 5) :
    p i = 1 / 5 := by
  rw [E8Substrate.PersistenceMaximin.maximin_iff] at hp
  rw [hp i]
  norm_num

end E8Constants.InterfaceGeometry
