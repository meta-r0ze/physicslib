import E8Action.WallEnergy
import Mathlib.Tactic

/-! **Experimental/candidate module.**

# Wall impedance at supplied gaps and momentum

At momentum `p`, the branch impedance is

```
Z(p) = √(E(p,m_low) / E(p,m_high)).
```

At `p = 0` this is the mass ratio; as `p` grows it tends to one.  This competes
with the phase-coherence requirement, which needs enough momentum when the mass
gap exceeds `π/43`.
-/

noncomputable section
namespace E8Action.WallImpedanceModel

open E8Action.WallEnergy

def wallImpedanceAt (p m0 m2 : ℝ) : ℝ :=
  Real.sqrt (wallEnergy p m0 / wallEnergy p m2)

end E8Action.WallImpedanceModel
