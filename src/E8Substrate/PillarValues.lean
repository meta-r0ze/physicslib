import E8Substrate.Impedance

/-!
# Exact pillar values at the E8 baseline

The Toll and Margin pillars of `impedance` at the E8 parameters, as exact rationals. One copy for
every library (HadronsSubstrate, PMAtoms, e8p).
-/

namespace E8Substrate

/-- The Toll pillar at the E8 baseline: `167/14090240`. -/
theorem tollTerm_val : tollTerm baseline = 167 / 14090240 := by
  norm_num [tollTerm, baseline, Parameters.nodeCapacity, Parameters.resolution]

/-- The Margin pillar at the E8 baseline: `1/343914`. -/
theorem marginTerm_val : marginTerm baseline = 1 / 343914 := by
  norm_num [marginTerm, baseline, Parameters.embeddingLoad, Parameters.intrinsicLoad]

end E8Substrate
