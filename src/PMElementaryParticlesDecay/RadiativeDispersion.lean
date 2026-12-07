import PMElementaryParticlesDecay.RadiativeIntegrals

/-!
# Electron-loop dispersion as a functional of the massive-photon rate

This is the integral in `tools/radiative_h2_electron_loop.py`: `Gamma1(lam)` is
in units alpha/(2 pi), with parent mass one and electron/parent mass ratio `me`.
The dispersive normalization is 1/6. Conversion to the running-coupling scheme
subtracts H1 (2/3) log(1/me), with no 1/(6 pi) constant.

`Gamma1` remains an explicit input: no closed massive-photon inclusive kernel,
absolute tail bound or certified numerical enclosure is available. The spectral
weight below is a named continuum-loop identification, not an E8 theorem. Its
bounds are proved as mathematics. Convergence is conditional on the absolute
massive-rate envelope; it is not inferred from the tool's fitted tail. Thus these
definitions do not certify 3.22034 or replace any scored coefficient.
-/
noncomputable section
namespace PMElementaryParticlesDecay.RadiativeDispersion
open MeasureTheory Set

/-- Electron-loop spectral weight, with s in parent-mass-squared units. -/
def spectralDensity (me s : ℝ) : ℝ :=
  (1 + 2*(me^2/s)) * Real.sqrt (1 - 4*(me^2/s))

/-- Integrand on s >= 4 me^2; Gamma1 uses photon mass sqrt(s). -/
def electronKernel (me : ℝ) (Gamma1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  spectralDensity me s * Gamma1 (Real.sqrt s) / s

/-- Dispersive coefficient in the low-energy alpha scheme. -/
def electronLoop (me : ℝ) (Gamma1 : ℝ → ℝ) : ℝ :=
  (1/6) * ∫ s in Ici (4*me^2), electronKernel me Gamma1 s

/-- Running-coupling conversion, in the tool's convention (no extra constant). -/
def runningElectronLoop (me : ℝ) (Gamma1 : ℝ → ℝ) : ℝ :=
  electronLoop me Gamma1 - (25/8 - Real.pi^2/2) * (2/3) * Real.log (1/me)

/-- A coarse uniform spectral bound on the physical integration domain. -/
theorem spectralDensity_bounds {me s : ℝ} (hs : 0 < s) (hthreshold : 4*me^2 ≤ s) :
    0 ≤ spectralDensity me s ∧ spectralDensity me s ≤ 3/2 := by
  have hu : 0 ≤ me^2/s := div_nonneg (sq_nonneg _) hs.le
  have hv : me^2/s ≤ 1/4 := by rw [div_le_iff₀ hs]; linarith
  have hr : Real.sqrt (1 - 4*(me^2/s)) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    nlinarith
  have hr0 := Real.sqrt_nonneg (1 - 4*(me^2/s))
  unfold spectralDensity
  constructor
  · positivity
  · calc
      (1 + 2*(me^2/s)) * Real.sqrt (1 - 4*(me^2/s)) ≤ (1 + 2*(me^2/s)) * 1 :=
        mul_le_mul_of_nonneg_left hr (by nlinarith)
      _ ≤ 3/2 := by nlinarith

/-- The massless spectral value is one (also for Lean's totalized division at zero). -/
theorem spectralDensity_zero (s : ℝ) : spectralDensity 0 s = 1 := by
  simp [spectralDensity]

/-- Absolute envelope needed to justify the improper integral. -/
theorem electronKernel_bound {me s : ℝ} (Gamma1 : ℝ → ℝ)
    (hs : 0 < s) (hthreshold : 4*me^2 ≤ s) :
    |electronKernel me Gamma1 s| ≤ (3/2) * |Gamma1 (Real.sqrt s) / s| := by
  obtain ⟨h0,h1⟩ := spectralDensity_bounds hs hthreshold
  unfold electronKernel
  rw [abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos hs,
    abs_div, abs_of_pos hs, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hs.le

/-- Conditional convergence: the missing absolute massive-rate envelope is explicit. -/
theorem electronKernel_integrable {me : ℝ} (hme : 0 < me) (Gamma1 : ℝ → ℝ)
    (hm : AEStronglyMeasurable (electronKernel me Gamma1) (volume.restrict (Ici (4*me^2))))
    (hi : IntegrableOn (fun s => |Gamma1 (Real.sqrt s) / s|) (Ici (4*me^2))) :
    IntegrableOn (electronKernel me Gamma1) (Ici (4*me^2)) := by
  apply (hi.const_mul (3/2 : ℝ)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [Real.norm_eq_abs]
  exact electronKernel_bound Gamma1 ((by positivity : 0 < 4*me^2).trans_le hs) hs

end PMElementaryParticlesDecay.RadiativeDispersion
