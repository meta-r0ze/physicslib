import PMConstants.GaugeSpectrum

/-!
# The W and Z masses: the on-shell target

`GaugeSpectrum.wMassSquared`, `zMassSquared` evaluate `g^2 = 4 pi alpha/sin^2` with `alpha` the
substrate's `alpha(0)`, `v` from `G_F` (`ElectroweakE8.fermi`: `G_F = 1/(sqrt2 v^2)`) and
`sin^2 = clockRatio` (the pole-mass ratio `1 - mW^2/mZ^2`). That is the tree-level on-shell
relation. The pole masses obey it divided by `1 - Delta r`, where `Delta r` collects the reads
the W and Z execute at their own mass (`ReadScale`: a read is evaluated at the mass of the
direction that executes it; `alpha(0)` is the photon's read):

  `mW^2 sin^2 (1 - Delta r) = pi alpha(0) / (sqrt2 G_F) = pi alpha(0) v^2`.

* `wOnShellSq`, `zOnShellSq`: the masses at a given `Delta r`; `tree_at_zero`: at `Delta r = 0`
  they are `wMassSquared`, `zMassSquared` (the earlier "uncorrected" values, 78.96 and 89.57 GeV).
* `on_shell_relation`: the relation above, for every `Delta r != 1`.
* `pi_alpha_over_fermi`: `pi alpha / (sqrt2 G_F) = pi alpha v^2`.
* `ratio_kept`: `Delta r` scales W and Z together, so the pole ratio stays `1 - clockRatio`.

`Delta r = Delta alpha - (c^2/s^2) Delta rho + remainder`. The leptonic `Delta alpha` from the
lepton rows is PMFermionConstants `LeptonScreening.deltaAlphaE8` (`0.0312 .. 0.0315`); the top
`Delta rho` from the t row is PMFermionConstants `TopScreening.deltaRhoE8` (`507/(5504 pi^2)`,
`0.00933 .. 0.00934`); the hadronic `Delta alpha` and the remainder are open (TODO).
`read_scale_relation`: the same relation with the screening moved into the coupling read at the
W's mass. `tools/wz_delta_r_check.py`.
-/

noncomputable section
namespace PMConstants.WZOnShell
open GaugeSpectrum ElectroweakE8

/-- `mW^2` at `Delta r`. -/
def wOnShellSq (a me Δr : ℝ) : ℝ := wMassSquared a me / (1 - Δr)
/-- `mZ^2` at `Delta r`. -/
def zOnShellSq (a me Δr : ℝ) : ℝ := zMassSquared a me / (1 - Δr)

theorem tree_at_zero (a me : ℝ) :
    wOnShellSq a me 0 = wMassSquared a me ∧ zOnShellSq a me 0 = zMassSquared a me := by
  simp [wOnShellSq, zOnShellSq]

/-- **The on-shell relation**: `mW^2 sin^2 (1 - Delta r) = pi alpha v^2`. -/
theorem on_shell_relation (a me Δr : ℝ) (h : Δr ≠ 1) :
    wOnShellSq a me Δr * clockRatio * (1 - Δr) = Real.pi * a * (vev a me) ^ 2 := by
  have h1 : (1 - Δr) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  calc wOnShellSq a me Δr * clockRatio * (1 - Δr) = wMassSquared a me * clockRatio := by
        unfold wOnShellSq
        field_simp
    _ = Real.pi * a * (vev a me) ^ 2 := w_mass_law a me

/-- `pi alpha / (sqrt2 G_F) = pi alpha v^2` (`G_F = 1/(sqrt2 v^2)`). -/
theorem pi_alpha_over_fermi (a me : ℝ) (hv : vev a me ≠ 0) :
    Real.pi * a / (Real.sqrt 2 * fermi a me) = Real.pi * a * (vev a me) ^ 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  unfold fermi
  field_simp

/-- **`Delta r` scales W and Z together**; the pole ratio stays `1 - clockRatio`. -/
theorem ratio_kept (a me Δr : ℝ) :
    wOnShellSq a me Δr = (1 - clockRatio) * zOnShellSq a me Δr := by
  unfold wOnShellSq zOnShellSq
  rw [mass_split]
  ring

/-- **The relation at the read scale.** Splitting `1 − Δr = (1 − Δα)(1 − Δr')`, the screening
`Δα` moves into the coupling read at the W's mass, `α_read = α(0)/(1 − Δα)` (`ReadScale`: a read is
evaluated at the mass of the direction that executes it), and the remainder `Δr'` stays:
`mW² sin² (1 − Δr') = π α_read v²`. -/
theorem read_scale_relation (a me Δα Δr' : ℝ) (h1 : Δα ≠ 1) (h2 : Δr' ≠ 1) :
    wOnShellSq a me (1 - (1 - Δα) * (1 - Δr')) * clockRatio * (1 - Δr') =
      Real.pi * (a / (1 - Δα)) * (vev a me) ^ 2 := by
  have hα : (1 - Δα) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hr : (1 - Δr') ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have hm := w_mass_law a me
  unfold wOnShellSq
  rw [show 1 - (1 - (1 - Δα) * (1 - Δr')) = (1 - Δα) * (1 - Δr') by ring,
    show Real.pi * (a / (1 - Δα)) * vev a me ^ 2 = Real.pi * a * vev a me ^ 2 / (1 - Δα) by ring, ← hm]
  field_simp

end PMConstants.WZOnShell
