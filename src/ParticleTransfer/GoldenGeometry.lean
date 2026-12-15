import ParticleAction.Transfer.FlavorConstants

/-! **Geometric golden ratio.**

A regular pentagon has side `1` and diagonal `d`.  Ptolemy applied to four
consecutive vertices gives

```
d * d = 1 * 1 + 1 * d,
```

i.e. `d² = 1 + d`.  The root above one is the golden ratio.  The 600-cell
contains pentagons (`SixHundredCell`).  The solar angle does not use it: it is the
in-cycle share `π/10` (`ConductionRule`).
-/

noncomputable section
namespace ParticleTransfer.GoldenGeometry

open ParticleTransfer

/-- The positive pentagon-diagonal ratio is the golden ratio. -/
theorem pentagon_ratio_eq_phi {d : ℝ} (hd : 1 < d) (h : d ^ 2 = 1 + d) :
    d = ParticleAction.Transfer.FlavorConstants.φ := by
  have hsq : (2 * d - 1) ^ 2 = 5 := by nlinarith
  have hpos : 0 < 2 * d - 1 := by linarith
  have hroot : 2 * d - 1 = Real.sqrt 5 := by
    calc
      2 * d - 1 = Real.sqrt ((2 * d - 1) ^ 2) := (Real.sqrt_sq hpos.le).symm
      _ = Real.sqrt 5 := by rw [hsq]
  unfold ParticleAction.Transfer.FlavorConstants.φ
  linarith


end ParticleTransfer.GoldenGeometry
