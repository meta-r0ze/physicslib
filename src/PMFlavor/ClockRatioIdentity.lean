import PMConstants.TableConsequences
import PMSubstrate.Impedance
import PMFlavor.FlavourConstants
import PMFlavor.CKM

/-!
# A legacy clock-ratio identity

The supplied rational expression equals PMConstants.clockRatio. This is an
arithmetic comparison identity. It is not the current weak fraction, whose
canonical readout is PMConstants.Values.weakFraction. No current flavour
observable or e8p row reads this identity. It remains a stated mathematical
result; its old shared-weak-mixing interpretation is retired.
-/

noncomputable section
namespace PMFlavor.ClockRatioIdentity
open PMSubstrate

/-- **Paper IV's weak mixing is Paper III's.** -/
theorem legacy_clock_ratio_identity :
    (43 : ℝ) / (4 * 43 + 3 * Real.pi * PMConstants.overhead / (2 * PMFlavor.CKM.s12) + (1 - PMConstants.overhead) * 5) =
      PMConstants.clockRatio ∧ PMConstants.clockRatio = 1849 / 8295 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, by norm_num [PMConstants.clockRatio, PMConstants.footprint, PMConstants.overhead]⟩
  unfold PMConstants.clockRatio PMConstants.footprint PMFlavor.CKM.s12
  rw [PMSubstrate.E8Values.Delta_eq, PMSubstrate.E8Values.RM_eq,
    PMSubstrate.E8Values.nu_eq, PMSubstrate.E8Values.sigma_eq]
  congr 1
  field_simp
  ring

end PMFlavor.ClockRatioIdentity
