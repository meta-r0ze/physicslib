import E8Constants.LinkCustodial

/-! **Interface correction `Δr`.**

The W/Z interface factor is `k`; the on-shell correction is

```
Δr = 1 - 1/k.
```

`deltaR_decomposition` is conditional on the supplied decomposition of 1/k.
-/

noncomputable section
namespace E8Constants.InterfaceCorrection

open E8Constants ElectroweakE8 CertifiedConstants GaugeSpectrum ElectroweakBounds

/-- On-shell interface correction. -/
def deltaR (k : ℝ) : ℝ := 1 - 1 / k

/-- The correction decomposes as screening minus the opposite-sign term. -/
theorem deltaR_decomposition {dα X k : ℝ}
    (hdec : 1 / k = 1 - dα + X) : deltaR k = dα - X := by
  unfold deltaR
  linarith

end E8Constants.InterfaceCorrection
