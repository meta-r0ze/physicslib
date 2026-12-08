import PMFermionConstants.RowTemplate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The light pair holds its composite's boundary covering

u and d are the only colour records at rest (`MassHop.time_steps_first_generation`,
`rest_on_time_steps`), and a lone colour record owns no boundary (EP
`ColourConfinement.coloured_support_unbounded`); their composites do (Hadrons
`NucleonInterface.no_flux_admissible`, `ColourSinglet`). One spin-half degree-one cover of an owned
sphere carries `pi chi` (`CorrectionsII.boundary_phase`, `spherical_phase`), the size of the lepton
holonomy term; the full curvature is `2 pi chi` (`CorrectionsII.GaussBonnet`).

**Reading (`CoveringAtRest`, not proved).** The covering phase of a sphere is booked once, by the
record that covers it:
* an owner holds it inside its own provision and saves it along a closing branch (`row_mu`: `-pi chi`;
  the tau, not closing, has no term; the electron is the unit);
* a moving colour record (s, c, b) carries it in its line, with no term;
* a record at rest that covers a boundary it does not own cannot hold it in a line or save it on an
  owned path, so it books it as provision: the light pair, one spin-half cover each, holds `2 pi chi`.

The reading leaves every existing row unchanged. Its one sharp consequence is the isospin-symmetric
ratio: with `(u + d)/2 = pi chi`, `s_over_mud` gives `ms/mud = 27.220` (FLAG 2024: `27.23(10)`).
The split between u and d is open (FC TODO, d row).
-/

noncomputable section
namespace PMFermionConstants.LightPair
open PMSubstrate PMSubstrate.E8Values RowTemplate CorrectionsII

/-- The light pair's covering: two spin-half covers of the composite's sphere. -/
def pairCovering : ℝ := 2 * Real.pi * chi

theorem pairCovering_eq : pairCovering = 4 * Real.pi := by
  unfold pairCovering
  rw [chi_eq]
  push_cast
  ring

/-- The s row's enclosure. -/
theorem strangeRow_bounds : (171.029 : ℝ) < strangeRow ∧ strangeRow < 171.030 := by
  have ht := toll_cert 4
  norm_num [toll_formula] at ht
  unfold strangeRow
  rw [row_s]
  norm_num [margin_exact, toll_formula, Delta_eq, D_eq] at *
  constructor <;> linarith [ht.1, ht.2]

/-- **ms/mud = 27.220** with `mud = pi chi` (FLAG 2024: `27.23(10)`). -/
theorem s_over_mud :
    (27.219 : ℝ) < strangeRow / (pairCovering / 2) ∧ strangeRow / (pairCovering / 2) < 27.221 := by
  have hs := strangeRow_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hc : pairCovering / 2 = 2 * Real.pi := by rw [pairCovering_eq]; ring
  have hpos : 0 < pairCovering / 2 := by rw [hc]; positivity
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos, hc]
  constructor <;> nlinarith

end PMFermionConstants.LightPair
